import Kernels.BinaryField.Carryless

namespace Kernels.BinaryField.Reduction
open Isa Spec.F128

theorem formula (a b c d : W) :
    let l := times a c
    let h := times b d
    let k := times (b ^^^ a) (d ^^^ c)
    let r := times h.2 0x87
    let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ r.1
    let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ r.2
    let z := times (h.1 ^^^ m1) 0x87
    (z.2 ^^^ (m0 ^^^ l.2)) ++ (z.1 ^^^ l.1) = mul (b ++ a) (d ++ c) := by
  simp only [mul, expand, reduce, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]
  rw [Carryless.crossLow, Carryless.crossHigh,
    show residue.extractLsb' 0 64 = 0x87 by decide]
  rw [show (times b d).1 ^^^ ((times a d).2 ^^^ (times b c).2 ^^^ (times (times b d).2 0x87).2) =
    (times b d).1 ^^^ (times a d).2 ^^^ (times b c).2 ^^^ (times (times b d).2 0x87).2 by ac_rfl]
  congr 1 <;> ac_rfl

end Kernels.BinaryField.Reduction
