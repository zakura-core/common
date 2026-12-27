import Hinoki.Stores
import Spec.F128

/-! The pair of memory XORs in the set-bit loop of `accumulate_shifted`.
In the PCLMUL-only build this segment starts at +0x149 and exits at +0x152. -/
namespace Hinoki.Pcl.Accumulate
open Isa Isa.Core Machine

def image : Image := ⟨false, [
  0x4f, 0x31, 0x0c, 0x2e,         -- xor [r14+r13], r9
  0x4f, 0x31, 0x54, 0x2e, 0x08],  -- xor [r14+r13+8], r10
  [0, 4, 9], []⟩

def slot (s : State) := s.reg 14 + s.reg 13
def value (m : Mem) (p : W) : Spec.F128.Element := m.word p 16 1 ++ m.word p 16 0

/-- Each event is a read-modify-write. The trace records one store, while
the decoded access also has `load := true` at that same address. -/
def trace (pc p : W) := [writeEvent pc p, writeEvent (pc + 4) (p + 8)]

structure Post (s t : State) : Prop where
  exitPC : t.rip = s.rip + 9
  stored : value t.mem (slot s) =
    Spec.F128.add (value s.mem (slot s)) (s.reg 10 ++ s.reg 9)
  registers : ∀ l, l ∉ [Loc.cf, Loc.of, Loc.zf, Loc.sf] → t.reg l = s.reg l
  frame : ∀ a, ¬ Within a (slot s) 16 → t.mem a = s.mem a

def xorMem (d : W) (r : Loc) : Micro :=
  let v := E.xor (.m 0) (.reg r)
  { acc := some { addr := .add (.reg 13) (.add (.reg 14) (.c d)),
                  size := 8, load := true, store := [v] },
    sets := X86.logicFlags 64 v }

theorem low : Machine.decode image 0 = some (xorMem 0 9, 4) := by decide +kernel
theorem high : Machine.decode image 4 = some (xorMem 8 10, 5) := by decide +kernel

private def after (s : State) (p : W) (r : Loc) (nx : W) : State :=
  let x := s.mem.word p 8 0 ^^^ s.reg r
  ⟨setAll s.reg [(.cf, 0), (.of, 0), (.zf, Op.eqz.eval x 0 0), (.sf, W.ext x 63 1)],
   s.mem.write p 8 [x], nx⟩

private theorem xorStep (s : State) (d p nx : W) (r : Loc) (u : Loc → W)
    (addr : s.reg 13 + (s.reg 14 + d) = p) :
    (xorMem d r).step (fun _ => 0) nx u s = some (after s p r nx, writeEvent s.rip p) := by
  subst p
  simp only [xorMem, Micro.step, Nat.mod_one]
  rfl

/-- The low-limb write cannot affect the next instruction fetch. -/
private theorem keepsCode {m : Mem} {base p : W}
    (hm : image.In base m) (hb : image.At (fun _ => True) base)
    (bound : p.toNat + 16 ≤ 2^64) (sep : Apart base image.bytes.length p 16) (x : W) :
    image.In base (m.write p 8 [x]) := by
  have safe : Link.Misses image base (writeEvent 0 p) :=
    Link.misses_of hb (.inr (.inr ⟨p, 16, sep, Nat.le_refl _, by change p.toNat + 8 ≤ _; omega, bound⟩))
  intro k b hk
  exact (ite_eq_right (safe rfl k (List.getElem?_eq_some_iff.mp hk).1)).trans (hm k b hk)

/-- The high-limb read still sees the original high word after the low-limb write. -/
private theorem keepsHigh (m : Mem) (p lo : W) :
    (m.write p 8 [lo]).word (p+8) 8 0 = m.word p 16 1 := by
  have eq : m.word (p+8) 8 0 = m.word p 16 1 := by
    unfold Mem.word
    rw [show BitVec.ofNat 64 (8*0) = 0#64 by rfl, BitVec.add_zero]
    rfl
  rw [← eq]
  apply Abi.word_congr
  intro j hj _
  have e : p + 8 + BitVec.ofNat 64 (8 * 0 + j) - p = BitVec.ofNat 64 (8+j) := by
    rw [BitVec.add_assoc, BitVec.add_comm p _, BitVec.add_sub_cancel]
    rw [Nat.zero_add, BitVec.ofNat_add]
    rfl
  unfold Mem.write
  rw [ite_eq_right (by rw [e, BitVec.toNat_ofNat]; omega)]

/-- Reorder disjoint stores to reuse the little-endian frame and readback lemmas. -/
private theorem writes (m : Mem) (p lo hi : W) :
    (m.write p 8 [lo]).write (p+8) 8 [hi] = put m p lo hi := by
  funext a
  unfold put Mem.write
  by_cases h : (a-p).toNat < 8
  · have hh : ¬(a-(p+8)).toNat < 8 := by
      rw [← BitVec.sub_sub, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]
      omega
    rw [ite_eq_right hh, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem possible : image.Possible (·.toNat % 1 = 0) := Link.fits_ok (by decide +kernel)

/-- The caller supplies a readable and writable 16-byte slot, the selected
coordinate in R13 (scaled by 16), and a contribution in R10:R9. The addition
itself works for every non-wrapping slot disjoint from this code. -/
theorem correct (s : State) (u : Choices)
    (mapped : image.In s.rip s.mem) (fits : image.At (fun _ => True) s.rip)
    (bound : (slot s).toNat + 16 ≤ 2^64)
    (sep : Apart s.rip image.bytes.length (slot s) 16) :
    ∃ t, runM X86.fetch .standard 2 u s = some (t, trace s.rip (slot s)) ∧ Post s t := by
  let p := slot s
  let mid := after s p 9 (s.rip + 4)
  let t := after mid (p+8) 10 (s.rip + 9)
  change Runs s u (trace s.rip p) (Post s)
  apply cons (t := mid)
  · rw [stepAt rfl low mapped (Eq.symm (BitVec.add_zero _))]
    exact xorStep _ _ p _ _ _ (by erw [BitVec.add_zero, BitVec.add_comm]; rfl)
  apply cons (t := t)
  · have hm : image.In s.rip mid.mem := keepsCode mapped fits bound sep _
    rw [stepAt rfl high hm rfl]
    exact xorStep _ _ (p+8) _ _ _ (by
      change s.reg 13 + (s.reg 14 + 8) = _
      rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 13)]; rfl)
  have out : t.mem = put s.mem p (s.mem.word p 16 0 ^^^ s.reg 9)
      (s.mem.word p 16 1 ^^^ s.reg 10) := by
    change ((s.mem.write p 8 [s.mem.word p 8 0 ^^^ s.reg 9]).write (p+8) 8
      [(s.mem.write p 8 [s.mem.word p 8 0 ^^^ s.reg 9]).word (p+8) 8 0 ^^^ s.reg 10]) = _
    rw [keepsHigh, writes]
    rfl
  refine ⟨t, rfl, rfl, ?_, ?_, ?_⟩
  · rw [out]
    exact (put_read _ _ _ _).trans BitVec.xor_append.symm
  · intro l h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨cf, ofl, zf, sf⟩ := h
    simp only [t, mid, after, setAll, cf, ofl, zf, sf, ite_false]
  · intro a ha
    rw [out]
    exact put_frame _ _ _ _ a ha bound

end Hinoki.Pcl.Accumulate
