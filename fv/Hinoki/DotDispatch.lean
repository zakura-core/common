import Hinoki.DotGuard
import Hinoki.AddPairs128
import Hinoki.AddPairs256

/-! The AVX2 executable calls the narrow helper for length zero or one.
The PCLMUL-only executable implements its own two-element loop. Each
comparison is unsigned, including for lengths above 2^63. -/
namespace Hinoki.DotDispatch
open Isa Isa.Core Machine

private def cmp (r : Loc) (k : W) :=
  X86.subFlags 64 (.reg r) (.c k) (.c 0) (.sub (.reg r) (.c k))

private def jump (be : Bool) (disp : W) : Micro :=
  let condition := if be then E.or (.reg .cf) (.reg .zf) else E.op1 .eqz (.reg .cf)
  { next := .branch condition (.add .next (.c disp)) }

def events (base : W) (a : Nat) :=
  [quiet (base + BitVec.ofNat 64 a), quiet (base + BitVec.ofNat 64 (a+4))]

/-- For a length below the threshold take the short path, otherwise
take the group path. Neither comparison nor branch touches data memory. -/
def Selects (I : Image) (a : Nat) (r : Loc) (threshold short group : Nat) : Prop :=
  ∀ (bmi1 : Bool) (base : W) (s : State) (u : Choices), I.In base s.mem →
    s.rip = base + BitVec.ofNat 64 a →
    ∃ t, Scan.run bmi1 2 u s = some (t, events base a) ∧
      t.rip = base + BitVec.ofNat 64 (if (s.reg r).toNat < threshold then short else group) ∧
      t.mem = s.mem ∧
      ∀ l : Loc, l ∉ [Loc.cf, Loc.of, Loc.zf, Loc.sf] → t.reg l = s.reg l

private def condition (be : Bool) (n k : W) :=
  let cf := W.ofBool (decide (n.toNat % 2^64 < k.toNat % 2^64 + 0))
  if be then cf ||| W.ofBool (decide (n-k = 0)) else W.ofBool (decide (cf = 0))

private theorem select {I : Image} {a : Nat} {r : Loc} {threshold short group : Nat}
    {k disp : W} {be : Bool}
    (x : I.a64 = false) (test : Scan.Decodes I a 4 (regs (cmp r k)))
    (branch : Scan.Decodes I (a+4) 2 (jump be disp))
    (choice : ∀ b n : W,
      (if condition be n k = 0 then b + BitVec.ofNat 64 (a+6)
        else b + BitVec.ofNat 64 (a+6) + disp) =
      b + BitVec.ofNat 64 (if n.toNat < threshold then short else group)) :
    Selects I a r threshold short group := by
  intro bmi1 b s u hm pc
  let v := update s (b + BitVec.ofNat 64 (a+4)) (u 0) (cmp r k) []
  let t := {v with rip := b + BitVec.ofNat 64 (if (s.reg r).toNat < threshold then short else group)}
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet (b + BitVec.ofNat 64 a)]) := by
    refine Scan.atOffset bmi1 x test hm pc ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v = some (t,[quiet (b + BitVec.ofNat 64 (a+4))]) := by
    refine Scan.atOffset bmi1 x branch (base := b) hm rfl ?_
    have q := choice b (s.reg r)
    unfold t
    rw [← q]
    cases be <;> rfl
  refine ⟨t, ?_, rfl, rfl, ?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, pure]
    rfl
  · intro l h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨cf,ofl,zf,sf⟩ := h
    simp only [t, v, update, cmp, X86.subFlags, X86.zs, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, setAll, cf, ofl, zf, sf, ite_false]

private theorem ae (n k : W) : condition false n k = 0 ↔ n.toNat < k.toNat := by
  simp only [condition, Nat.mod_eq_of_lt n.isLt, Nat.mod_eq_of_lt k.isLt, Nat.add_zero]
  by_cases h : n.toNat < k.toNat <;> simp [h, W.ofBool]

private theorem be (n : W) : condition true n 1 = 0 ↔ ¬ n.toNat < 2 := by
  have z : n - 1 = 0 ↔ n.toNat = 1 := by
    rw [BitVec.toNat_eq, BitVec.toNat_sub, show (1 : W).toNat = 1 by rfl,
        show (0 : W).toNat = 0 by rfl]
    omega
  simp only [condition, Nat.mod_eq_of_lt n.isLt, show (1 : W).toNat = 1 by rfl, z]
  by_cases h : n.toNat < 1
  · simp [h, W.ofBool, show n.toNat ≠ 1 by omega, show n.toNat < 2 by omega]
  · by_cases e : n.toNat = 1
    · simp [e, W.ofBool]
    · simp [h, e, W.ofBool, show ¬ n.toNat < 2 by omega]

theorem avx2 : Selects Dot.image 0x3b 2 2 0x4b 0x41 := by
  apply select (k := 1) (disp := 10) (be := true) rfl (by decide +kernel) (by decide +kernel)
  intro b n
  simp only [be, BitVec.add_assoc]
  split <;> first | rfl | (split <;> first | rfl | omega)

theorem pclmul : Selects Pcl.Dot.image 0x17 6 2 0x1d 0x3c := by
  apply select (k := 2) (disp := 31) (be := false) rfl (by decide +kernel) (by decide +kernel)
  intro b n
  simp only [ae, BitVec.add_assoc, show (2 : W).toNat = 2 by rfl]
  split <;> first | rfl | (split <;> first | rfl | omega)

theorem helper128 : Selects AddPairs128.image 0 2 2 6 0x25 := by
  apply select (k := 2) (disp := 31) (be := false) rfl (by decide +kernel) (by decide +kernel)
  intro b n
  simp only [ae, BitVec.add_assoc, show (2 : W).toNat = 2 by rfl]
  split <;> first | rfl | (split <;> first | rfl | omega)

theorem helper256 : Selects AddPairs256.image 0 2 4 6 0x25 := by
  apply select (k := 4) (disp := 31) (be := false) rfl (by decide +kernel) (by decide +kernel)
  intro b n
  simp only [ae, BitVec.add_assoc, show (4 : W).toNat = 4 by rfl]
  split <;> first | rfl | (split <;> first | rfl | omega)

end Hinoki.DotDispatch
