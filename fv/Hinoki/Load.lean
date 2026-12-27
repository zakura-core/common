import Hinoki.Kernel
import Hinoki.Row

/-! Recover a lane from the *current* stack, including the scaled offset in R8.
The first pass and subsequent iterations share this code. -/
namespace Hinoki.Load
open Isa Isa.Core Machine

private def shifted := (E.reg 8).shl 4
private def fetchWord (disp : W) (r : Loc) : Micro :=
  { acc := some { addr := .add (.reg 8) (.add (.reg 4) (.c disp)), size := 8, load := true },
    sets := [(r, .m 0)] }

private theorem mov : decode Kernel.image 0x9e = some (regs [(8, .reg 2)], 3) := by decide +kernel
private theorem shl : decode Kernel.image 0xa1 = some (regs
    ([(8, shifted), (.cf, (E.reg 8).ext 60 1)] ++ X86.zs 64 shifted) [.of], 4) := by decide +kernel
private theorem lo : decode Kernel.image 0xa5 = some (fetchWord 0 7, 4) := by decide +kernel
private theorem hi : decode Kernel.image 0xa9 = some (fetchWord 8 6, 5) := by decide +kernel

def read (pc p : W) : Event := ⟨pc, p, 8, false, []⟩

def events (base p : W) :=
  [quiet (base + 0x9e), quiet (base + 0xa1), read (base + 0xa5) p,
   read (base + 0xa9) (p + 8)]

private def loaded (s : State) (next p : W) (r : Loc) : State :=
  ⟨fun x => if x = r then s.mem.word p 8 0 else s.reg x, s.mem, next⟩

private theorem loadStep {s : State} {u : Choices} {a n r : Nat} {disp p base : W}
    {es : List Event} {P : State → Prop}
    (inst : decode Kernel.image a = some (fetchWord disp r, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 8 + (s.reg 4 + disp) = p)
    (k : Runs (loaded s (base + BitVec.ofNat 64 (a+n)) p r) (fun i => u (i+1)) es P) :
    Runs s u (read (base + BitVec.ofNat 64 a) p :: es) P := by
  refine cons ?_ k
  rw [stepAt rfl inst hm pc]
  simp only [fetchWord, Micro.step, Nat.mod_one, List.map_nil, List.all_nil, List.append_nil,
    setAll, List.map_cons, E.add, E.op2, E.c, E.reg, E.m, E.eval, Src.eval, Op.eval, pc, ptr]
  rfl

private theorem offset {s : State} {i : Fin 128}
    (idx : s.reg 2 = BitVec.ofNat 64 i.val) :
    s.reg 2 <<< 4 = BitVec.ofNat 64 (16 * i.val) := by
  rw [idx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

structure Post (base : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = base + 0xae
  mem : t.mem = s.mem
  index : t.reg 8 = BitVec.ofNat 64 (16 * i.val)
  value : t.reg 6 ++ t.reg 7 = weight t.mem (t.reg 4) i
  frame : ∀ r : Loc, r ∉ [6, 7, 8, Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x9e)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val) :
    ∃ t, runM X86.fetch .standard 4 u s = some (t, events base (address (s.reg 4) i)) ∧
      Post base s t i := by
  change Runs s u (events base (address (s.reg 4) i)) (fun t => Post base s t i)
  have ptr := offset idx
  unfold events
  rw [← pc]
  refine regStep (base := base) rfl mov ?_ ?_ ?_
  · exact hm
  · exact pc
  refine regStep (base := base) rfl shl ?_ ?_ ?_
  · exact hm
  · rfl
  refine loadStep (base := base) lo ?_ ?_ ?_ ?_
  · exact hm
  · rfl
  · change (s.reg 2 <<< 4) + (s.reg 4 + 0) = _
    rw [ptr, show s.reg 4 + 0 = s.reg 4 from BitVec.add_zero _, BitVec.add_comm]; rfl
  refine loadStep (base := base) hi ?_ ?_ ?_ ?_
  · exact hm
  · rfl
  · change (s.reg 2 <<< 4) + (s.reg 4 + 8) = _
    rw [ptr, ← BitVec.add_assoc, BitVec.add_comm _ (s.reg 4)]; rfl
  refine ⟨_, rfl, rfl, rfl, ptr, ?_, ?_⟩
  · let p := address (s.reg 4) i
    change s.mem.word (p+8) 8 0 ++ s.mem.word p 8 0 =
      s.mem.word p 16 1 ++ s.mem.word p 16 0
    simp only [Mem.word, Nat.mul_zero, BitVec.add_zero]
    rfl
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h6, h7, h8, cf, zf, sf, ofl⟩ := h
    simp only [loaded, update, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, setAll, X86.zs, h6, h7, h8, cf, zf, sf, ofl, ite_false]

end Hinoki.Load
