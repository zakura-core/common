import Kernels.BinaryField.X86.SingleBody
import Isa.Abi

namespace Kernels.BinaryField.X86.Single
open Isa Isa.Core Spec.F128

theorem load_store (m : Mem) (p : W) (v : Element) :
    loadElement (storeElement m p v) p = v := by
  let ws := [v.extractLsb' 0 64, v.extractLsb' 64 64]
  have limb (i : Nat) (hi : i < 2) : (storeElement m p v).word p 16 i = ws.getD i 0 := by
    apply Abi.eq_of_bytes
    intro j hj
    rw [← Abi.word_byte _ _ _ _ _ hj (by omega)]
    change m.write p 16 ws _ = _
    rw [Mem.write, BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8*i+j < 2^64 by omega), ite_eq_left (by omega),
      Abi.byteOf_cell, show (8*i+j)/8 = i by omega, show (8*i+j)%8 = j by omega]
  rw [loadElement, limb 1 (by decide), limb 0 (by decide)]
  exact BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)

theorem store_out (m : Mem) (p : W) (v : Element) (a : W)
    (fits : p.toNat + 16 ≤ 2^64) (out : ¬ Within a p 16) :
    storeElement m p v a = m a := by
  unfold Within at out
  exact ite_eq_right (by rw [BitVec.toNat_sub]; omega)

theorem store_image {m : Mem} {I : Image} {b p : W}
    (hm : I.In b m) (fits : b.toNat + I.bytes.length ≤ 2^64)
    (bound : p.toNat + 16 ≤ 2^64) (sep : Apart b I.bytes.length p 16)
    (v : Element) : I.In b (storeElement m p v) := by
  intro k x hx
  refine (store_out _ _ _ _ bound ?_).trans (hm k x hx)
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  unfold Apart at sep
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Kernels.BinaryField.X86.Single
