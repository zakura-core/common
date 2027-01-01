import Artifacts.HinokiSelfCheck.ShiftedAvxAll

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages

set_option maxRecDepth 8000

private def memory : Mem := fun a =>
  if a.toNat < avx2PC.toNat then
    if a = ShiftedImages.residue then 0x87 else if a = 0x8000a then 5 else 0
  else avx2.bytes[(a-avx2PC).toNat]?.getD 0

private theorem image : avx2.In avx2PC memory := by
  intro k x hx
  have hk : k < 614 := (List.getElem?_eq_some_iff.mp hx).1
  have ge : ¬ (avx2PC + BitVec.ofNat 64 k).toNat < avx2PC.toNat := by
    have fit : avx2PC.toNat + 614 ≤ 2^64 := by decide +kernel
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [memory,ite_eq_right ge,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hx]
  rfl

private def regsFor (n : Nat) : Loc → W
  | 1 | 6 => BitVec.ofNat 64 n
  | 2 => 0x30000
  | 4 => 0x80008
  | 7 => 0x20000
  | 8 => 0x0123456789abcdef
  | 9 => 0xfedcba9876543210
  | _ => 0

private def sample (n : Nat) : State := ⟨regsFor n,memory,avx2PC⟩

local instance (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

/-- The range includes both short paths, repeated groups, pair and odd tails.
The upper bound reflects only the spacing of the two sample buffers. -/
theorem possible (n : Nat) (hn : n ≤ 4096) :
    ∃ s, Valid avx2PC s ∧ (s.reg 6).toNat = n ∧
      Apart (s.reg 7) (16*n) (s.reg 2) (16*n) ∧ s.mem.word (s.reg 4) 8 0 = 0x50000 := by
  have len : ((sample n).reg 6).toNat = n := by
    change (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sep : Apart ((sample n).reg 7) (16*n) ((sample n).reg 2) (16*n) := by
    left
    change 0x20000+16*n ≤ 0x30000
    omega
  have sp : (sample n).reg 4 = 0x80008 := rfl
  have src : (sample n).reg 7 = 0x20000 := rfl
  have dst : (sample n).reg 2 = 0x30000 := rfl
  refine ⟨sample n,?_,len,sep,?_⟩
  · refine ⟨⟨image,rfl,?_,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [sp]
      constructor <;> decide +kernel
    · rw [sp]; decide
    · rw [sp]; decide
    · rw [len,src,dst]
      refine ⟨by decide +kernel,by omega,⟨by decide,?_⟩,⟨by decide,?_⟩,.inr sep,?_⟩
      · change 0x20000+16*n ≤ 2^64
        omega
      · change 0x30000+16*n ≤ 2^64
        omega
      · right
        have lower : 0x40000 ≤ avx2PC.toNat := by decide +kernel
        change 0x30000+16*n ≤ avx2PC.toNat
        omega
    · rw [len,sp]
      left
      rw [show ((0x80008 : W) - 24).toNat = 0x7fff0 by decide]
      change 0x20000+16*n ≤ 0x7fff0
      omega
    · rw [len,sp]
      left
      rw [show ((0x80008 : W) - 24).toNat = 0x7fff0 by decide]
      change 0x30000+16*n ≤ 0x7fff0
      omega
    · change memory.word (residuePtr avx2PC) 8 0 = 0x87
      decide +kernel
    · decide +kernel
    · rw [sp]; decide +kernel
    · rw [len]
      right
      have lower : 0x40000 ≤ ShiftedImages.residue.toNat := by decide +kernel
      change 0x30000+16*n ≤ ShiftedImages.residue.toNat
      omega
  · change memory.word 0x80008 8 0 = 0x50000
    decide +kernel

end Artifacts.HinokiSelfCheck.ShiftedAvx
