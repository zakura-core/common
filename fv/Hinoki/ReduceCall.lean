import Hinoki.Caller
import Hinoki.LinkedBasis

/-! The boundary in reduce immediately before the argument setup. We derive
the complete kernel contract from the caller's stack layout and inputs. -/
namespace Hinoki.ReduceCall
open Isa Isa.Core Machine Caller AccumulateShifted

/-- Stack space below the caller's RSP includes CALL's saved continuation,
the 2088 bytes reserved by the kernel and the external copy's budget. -/
def bottom (s : State) (scratch : Nat) := s.reg 4 - BitVec.ofNat 64 (scratch+2096)

structure Valid (base target : W) (scratch : Nat) (s : State) : Prop where
  pc : s.rip = site base
  caller : Caller.image.In (site base) s.mem
  kernel : Kernel.image.In base s.mem
  table : Basis.snapshot (basis base) s.mem = Basis.image
  lower : 0x26eca0 ≤ base.toNat
  aligned : base.toNat % 16 = 0
  upper : base.toNat + 0x889c0 + 8 ≤ 2^64
  resolved : s.mem.word (Call.slot base) 8 0 = target
  nonnull : target ≠ 0
  stack : scratch + 2096 ≤ (s.reg 4).toNat
  push : 8 ≤ scratch
  abi : (s.reg 4).toNat % 16 = 0
  locals : (s.reg 4).toNat + 0x120 + 2048 ≤ 2^64
  input : (weights s).toNat + 2048 ≤ 2^64
  slices : (Caller.inputSlices s).toNat + 2048 ≤ 2^64
  sliceAlign : (Caller.inputSlices s).toNat % 16 = 0
  codeStack : Apart base 0x337 (bottom s scratch) (scratch+2096)
  tableStack : Apart (basis base) 2064 (bottom s scratch) (scratch+2096)
  gotStack : Apart (Call.slot base) 8 (bottom s scratch) (scratch+2096)
  weightsStack : Apart (weights s) 2048 (bottom s scratch) (scratch+2096)
  slicesStack : Apart (Caller.inputSlices s) 2048 (bottom s scratch) (scratch+2096)
  codeOut : Apart base 0x337 (values s) 2048
  tableOut : Apart (basis base) 2064 (values s) 2048
  gotOut : Apart (Call.slot base) 8 (values s) 2048
  weightsOut : Apart (weights s) 2048 (values s) 2048
  slicesOut : Apart (Caller.inputSlices s) 2048 (values s) 2048

variable {base target : W} {scratch : Nat} {s a t : State}

private theorem bottom_nat (h : Valid base target scratch s) :
    (bottom s scratch).toNat = (s.reg 4).toNat - (scratch+2096) := by
  have := h.stack
  rw [bottom, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem workspace (h : Valid base target scratch s) (p : Caller.Post base s a) :
    Copy.floor a scratch = bottom s scratch := by
  apply BitVec.eq_of_toNat_eq
  have st := h.stack
  have sp : (a.reg 4).toNat = (s.reg 4).toNat - 8 := by
    rw [p.sp, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega
  rw [Copy.floor_nat (by omega), bottom_nat h, sp]; omega

private theorem untouched (h : Valid base target scratch s) (p : Caller.Post base s a)
    {q : W} {n : Nat} (fit : q.toNat + n ≤ 2^64)
    (apart : Apart q n (bottom s scratch) (scratch+2096)) (i : Nat) (hi : i < n) :
    a.mem (q + BitVec.ofNat 64 i) = s.mem (q + BitVec.ofNat 64 i) := by
  have st := h.stack
  apply p.frame
  rw [Apart, bottom_nat h] at apart
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub,
    show (8 : W).toNat = 8 by rfl]
  omega

theorem enter (h : Valid base target scratch s) (p : Caller.Post base s a) :
    LinkedBasis.Valid base target scratch a := by
  have st := h.stack
  have up := h.upper
  have lo := h.lower
  have abi := h.abi
  have localFits := h.locals
  have sp : (a.reg 4).toNat = (s.reg 4).toNat - 8 := by
    rw [p.sp, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega
  have out : (values s).toNat = (s.reg 4).toNat + 0x120 := by
    rw [values, BitVec.toNat_add, show (0x120 : W).toNat = 0x120 by rfl]; omega
  have ptr : (basis base).toNat = base.toNat - 0x26eca0 := by
    rw [basis, BitVec.toNat_sub, show (0x26eca0 : W).toNat = 0x26eca0 by rfl]; omega
  have got : (Call.slot base).toNat + 8 ≤ 2^64 := by
    rw [Call.slot, BitVec.toNat_add, show (0x889c0 : W).toNat = 0x889c0 by rfl]; omega
  have sep {q : W} {n k : Nat} (ap : Apart q n (bottom s scratch) (scratch+2096)) (le : k ≤ n) :
      Apart q k (Copy.floor a scratch) (scratch+2088) := by
    rw [workspace h p]; unfold Apart at *; omega
  refine ⟨⟨⟨?_, p.pc, by omega, by omega, h.push, by omega, by omega,
    sep h.codeStack (by decide), up, sep h.gotStack (by decide), ?_, h.nonnull,
    by rw [p.src]; exact h.input, by rw [p.src]; exact sep h.weightsStack (by decide),
    by rw [p.slices]; exact h.slices, by rw [p.slices]; exact h.sliceAlign,
    by rw [p.slices]; exact sep h.slicesStack (by decide),
    by rw [p.out, out]; omega, ?_⟩, lo, ?_, sep h.tableStack (by decide), ?_,
    by rw [p.slices,p.out]; exact h.slicesOut, by rw [p.src,p.out]; exact h.weightsOut,
    ?_, by rw [p.out]; exact h.gotOut, ?_⟩, ?_, sep h.tableStack (by decide), by rw [p.out]; exact h.tableOut⟩
  · intro i b hb
    have lt : i < Kernel.code.length := (List.getElem?_eq_some_iff.mp hb).1
    rw [Kernel.layout.1] at lt
    exact (untouched h p (by omega) h.codeStack i (by omega)).trans (h.kernel i b hb)
  · refine Eq.trans ?_ h.resolved
    apply Abi.word_congr
    intro j _ hj
    exact untouched h p got h.gotStack _ hj
  · rw [Apart, workspace h p, bottom_nat h, p.out, out]; omega
  · have := h.aligned
    rw [ptr]; omega
  · have := h.tableOut
    rw [p.out]; unfold Apart at *; omega
  · have := h.codeOut
    rw [p.out]; unfold Apart at *; omega
  · rw [Apart, sp, p.out, out]; omega
  · apply Basis.mapped_iff.mpr
    intro i hi
    rw [← Basis.mapped_iff.mp h.table i hi, Mem.bytes, Mem.bytes]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [Abi.add_ofNat]
    exact untouched h p (by omega) h.tableStack _ (by omega)

structure Result (base : W) (scratch : Nat) (s t : State) : Prop where
  pc : t.rip = base + 0x336
  sp : t.reg 4 = s.reg 4
  saved : ∀ l, l ∈ calleeSaved → t.reg l = s.reg l
  output : view t.mem (values s) =
    Spec.TracePacking.accumulate (view s.mem (values s)) (view s.mem (weights s))
      Spec.Basis.dual (view s.mem (Caller.inputSlices s))
  table : Basis.snapshot (basis base) t.mem = Basis.image
  frame : ∀ x, ¬ Within x (bottom s scratch) (scratch+2096) →
    ¬ Within x (values s) 2048 → t.mem x = s.mem x

private theorem finish (h : Valid base target scratch s) (p : Caller.Post base s a)
    (r : LinkedBasis.Result base scratch a t) : Result base scratch s t := by
  have st := h.stack
  have localFits := h.locals
  have out : (values s).toNat = (s.reg 4).toNat + 0x120 := by
    rw [values, BitVec.toNat_add, show (0x120 : W).toNat = 0x120 by rfl]; omega
  have same {q : W} (fit : q.toNat + 2048 ≤ 2^64)
      (ap : Apart q 2048 (bottom s scratch) (scratch+2096)) :
      view a.mem q = view s.mem q := by
    apply view_frame fit
    intro x hx
    apply p.frame
    rw [Apart, bottom_nat h] at ap
    rw [Within] at hx
    rw [Within, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]
    omega
  have dst : Apart (values s) 2048 (bottom s scratch) (scratch+2096) := by
    rw [Apart, bottom_nat h, out]; omega
  refine ⟨by rw [r.pc, p.sp, p.ret], by rw [r.sp, p.sp, BitVec.sub_add_cancel],
    fun l hl => (r.saved l hl).trans (p.saved l hl), ?_, r.table, ?_⟩
  · have eq := r.values
    rw [p.out, p.src, p.slices, same (by omega) dst, same h.input h.weightsStack,
      same h.slices h.slicesStack] at eq
    exact eq
  · intro x ns no
    rw [Within, bottom_nat h] at ns
    refine (r.frame x ?_ (by rw [p.out]; exact no)).trans (p.frame x ?_)
    · rw [Within, workspace h p, bottom_nat h]
      intro hx
      exact ns ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.add_le_add_left (by decide : 2088 ≤ 2096) scratch) _)⟩
    · rw [Within, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega

/-- Start at the lane-weight load in reduce. Execute through the direct call and the
kernel's indirect call. Every permitted libc return leads back to reduce. -/
theorem correct (bmi1 : Bool) (h : Valid base target scratch s) (u : Choices) :
    ∃ a c, Scan.run bmi1 15 u s =
        some (c, Caller.events base s ++ Entry.beforeEvents base target a) ∧
      Caller.Post base s a ∧ LinkedBasis.Valid base target scratch a ∧
      Libc.Args target scratch c ∧ (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (body base a).length + 7) u' w =
          some (t, afterEvents base a w) ∧ Result base scratch s t := by
  have st := h.stack
  obtain ⟨a, call, p⟩ := Caller.correct bmi1 s u base h.caller h.pc (by omega)
  have valid := enter h p
  obtain ⟨_, c, start, _, _, args, possible, tail⟩ :=
    LinkedBasis.correct bmi1 valid (fun j => u (j+4))
  refine ⟨a, c, Scan.append call start, p, valid, args, possible, ?_⟩
  intro w ret u'
  obtain ⟨t, steps, result⟩ := tail w ret u'
  exact ⟨t, steps, finish h p result⟩

/-- The full table and nonzero first weight and slice coexist in a valid layout. -/
theorem possible : ∃ s, Valid 0x400000 0x50000 4096 s ∧
    weight s.mem (weights s) 0 = 1 ∧ weight s.mem (Caller.inputSlices s) 0 = 1 := by
  let reg : Loc → W := fun r =>
    if r = 4 then 0x80010 else 0x40000
  let m : Mem := fun a => if 0x400322 ≤ a.toNat ∧ a.toNat < 0x400336 then
    Caller.image.bytes[(a - site 0x400000).toNat]?.getD 0 else
    if 0x400000 ≤ a.toNat ∧ a.toNat < 0x400322 then
    Kernel.image.bytes[(a-0x400000).toNat]?.getD 0 else if a.toNat = 0x4889c2 then 5 else
    if a.toNat = 0x40032 then 2 else
    if a.toNat = 0x20000 ∨ a.toNat = 0x40000 then 1 else
    if a.toNat < 0x191360 ∨ 0x191b70 ≤ a.toNat then 0 else
    let off := a.toNat - 0x191360
    byteOf (Basis.limbs (Basis.element (off / 16))) (off % 16)
  refine ⟨⟨reg, m, site 0x400000⟩, ?_, ?_, ?_⟩
  constructor
  · rfl
  · intro k b hb
    have lt : k < 20 := by
      have lt : k < Caller.code.length := (List.getElem?_eq_some_iff.mp hb).1
      exact lt
    have below : 0x400322 ≤ (site 0x400000 + BitVec.ofNat 64 k).toNat ∧
        (site 0x400000 + BitVec.ofNat 64 k).toNat < 0x400336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (site 0x400000).toNat = 0x400322 by rfl]
      omega
    change m _ = _
    unfold m
    rw [ite_eq_left below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hb]; rfl
  · intro k b hb
    have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hb).1
    rw [Kernel.layout.1] at lt
    have below : 0x400000 ≤ ((0x400000 : W) + BitVec.ofNat 64 k).toNat ∧
        ((0x400000 : W) + BitVec.ofNat 64 k).toNat < 0x400322 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x400000 : W).toNat = 4194304 by rfl]; omega
    change m _ = _
    unfold m
    rw [ite_eq_right (by omega), ite_eq_left below, BitVec.add_comm,
      BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hb]; rfl
  · apply Basis.mapped_iff.mpr
    intro i hi
    unfold Mem.bytes Basis.bytes
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have addr : (basis 0x400000 + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 j).toNat =
        0x191360 + 16*i + j := by
      rw [Abi.add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (basis 0x400000).toNat = 0x191360 by rfl]
      omega
    change m (basis 0x400000 + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 j) = _
    unfold m
    rw [addr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    rw [show (0x191360 + 16*i + j - 0x191360) / 16 = i by omega,
      show (0x191360 + 16*i + j - 0x191360) % 16 = j by omega]
  all_goals try unfold Apart
  all_goals decide +revert

end Hinoki.ReduceCall
