import Spec.TraceInitial

/-! Arithmetic behind the two target-bit selection blocks in reduce.
The instruction-level proofs must establish the register inputs and
show that these operations are performed for each index. -/
namespace Hinoki.TargetBit
open Spec.F128 Spec.TracePacking

/-- SHLD with old destination zero and source one, then a pair of
conditional moves based on bit six of the count. -/
def masks (i : Index) : Limb × Limb :=
  let n := i.val % 64
  let shifted : Limb := 1 <<< n
  let higher : Limb := 1 >>> (64 - n)
  if i.val.testBit 6 then (shifted, 0) else (higher, shifted)

/-- Check every legal count, including the zero count at index 64. -/
theorem mask : ∀ i : Index,
    (masks i).1 ++ (masks i).2 = BitVec.twoPow 128 i.val ∧
    BitVec.twoPow 128 i.val ≠ 0 := by decide +kernel

def select (hi lo : Limb) (i : Index) : Element :=
  let combined := (hi &&& (masks i).1) ||| (lo &&& (masks i).2)
  let bit : Limb := if combined = 0#64 then 0 else 1
  (bit <<< 57) ++ 0#64

private theorem zero (a b : Limb) : a ||| b = 0#64 ↔ a ++ b = 0#128 := by
  rw [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    rfl
  · intro eq
    have h := congrArg (fun x : Element => x.extractLsb' 64 64) eq
    have l := congrArg (fun x : Element => x.extractLsb' 0 64) eq
    simp at h l
    exact ⟨(BitVec.extractLsb'_append_eq_left (a := a) (b := b)).symm.trans h,
      (BitVec.extractLsb'_append_eq_right (a := a) (b := b)).symm.trans l⟩

theorem correct (hi lo : Limb) (i : Index) :
    select hi lo i = if (hi ++ lo).getLsbD i.val then rho else 0 := by
  simp only [select, zero, ← BitVec.and_append, (mask i).1, BitVec.and_twoPow, rho_value]
  have hm : BitVec.twoPow (64+64) i.val ≠ 0#128 := (mask i).2
  cases (hi ++ lo).getLsbD i.val <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    hm] <;> rfl

/-- Both builds omit the two mixed products when squaring a seed.
The target bit is combined by XOR into the high result word. -/
theorem initial_value (seeds : Row) (dot : Element) (hi lo : Limb) (i : Index) :
    let x := seeds i
    let a := x.extractLsb' 0 64
    let b := x.extractLsb' 64 64
    let square := reduce ⟨(times a a).1, (times a a).2, (times b b).1, (times b b).2⟩
    square ^^^ mul (Spec.Basis.dual i) dot ^^^ select hi lo i ^^^ x =
      initial seeds dot (hi ++ lo) i := by
  dsimp only
  rw [correct, initial]
  have sq := congrArg reduce (Spec.Basis.expand_sq (seeds i))
  rw [← sq]
  unfold add
  ac_rfl

end Hinoki.TargetBit
