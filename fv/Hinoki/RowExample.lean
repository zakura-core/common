import Hinoki.RowEntry

/-! A concrete row-builder entry state for the linked prefix and its callee.
All three input rows consist of field ones. Claim has its own storage,
with target one at offset 32 and a pointer to the weights at offset 48. -/
namespace Hinoki.BuildRow
open Isa Isa.Core Machine Caller AccumulateShifted ReduceCall

private def memory : Mem := fun a =>
  if 0x400180 ≤ a.toNat ∧ a.toNat < 0x400322 then
    ReducePrefix.image.bytes[(a - ReducePrefix.entry 0x400000).toNat]?.getD 0 else
  if 0x400322 ≤ a.toNat ∧ a.toNat < 0x400336 then
    Caller.image.bytes[(a - site 0x400000).toNat]?.getD 0 else
  if 0x400000 ≤ a.toNat ∧ a.toNat < 0x400180 then
    Kernel.image.bytes[(a - 0x400000).toNat]?.getD 0 else
  if a.toNat = 0x4889c2 then 5 else
  if a.toNat = 0x30032 then 2 else
  if a.toNat = 0x30020 ∨ (0x20000 ≤ a.toNat ∧ a.toNat < 0x22800 ∧ a.toNat % 16 = 0) then 1 else
  if a.toNat < 0x191360 ∨ 0x191b70 ≤ a.toNat then 0 else
  let off := a.toNat - 0x191360
  byteOf (Basis.limbs (Basis.element (off / 16))) (off % 16)

private theorem ones (p : W) (start : 0x20000 ≤ p.toNat) (stop : p.toNat ≤ 0x22000)
    (aligned : p.toNat % 16 = 0) (i : Fin 128) : weight memory p i = 1 := by
  have entry := address_nat (sp := p) (by omega) i
  have addr (k j : Nat) (bound : 8*k+j < 16) :
      (address p i + BitVec.ofNat 64 (8*k+j)).toNat = p.toNat + 16*i.val + (8*k+j) := by
    rw [BitVec.toNat_add, entry, BitVec.toNat_ofNat]; omega
  have unit : ∀ j : Fin 8, byteOf [1] j.val = if j.val = 0 then 1 else 0 := by decide +kernel
  have zero : ∀ j : Fin 8, byteOf [0] j.val = 0 := by decide +kernel
  have hi : memory.word (address p i) 16 1 = 0 := by
    apply Abi.eq_of_bytes
    intro j hj
    rw [← Abi.word_byte _ _ _ _ _ hj (by omega), zero ⟨j,hj⟩]
    unfold memory
    rw [addr _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
  have lo : memory.word (address p i) 16 0 = 1 := by
    apply Abi.eq_of_bytes
    intro j hj
    rw [← Abi.word_byte _ _ _ _ _ hj (by omega), unit ⟨j,hj⟩]
    unfold memory
    rw [addr _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases isZero : j = 0
    · rw [ite_eq_left (by omega), ite_eq_left isZero]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right isZero]
  rw [weight, hi, lo]; rfl

private def reg : Loc → W := fun r =>
    if r = 4 then 0x80010 else if r = 5 then 0x30000 else if r = 15 then 0x21000 else
    if r = 14 then 0x22000 else if r = 0 then 1 else 0

/-- Both releases admit the same nonzero mask, target and row contents. -/
theorem possible : ∃ s, Valid 0x400000 0x50000 4096 s ∧
    InitSetup.mask s = (1 : Spec.F128.Element) ∧
    InitSetup.hi s ++ InitSetup.lo s = (1 : Spec.F128.Element) ∧
    (∀ i, weight s.mem (s.reg 15) i = 1) ∧
    (∀ i, weight s.mem (weights s) i = 1) ∧
    (∀ i, weight s.mem (Caller.inputSlices s) i = 1) := by
  refine ⟨⟨reg, memory, entry 0x400000⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rfl
    · intro k b hb
      have lt : k < ReducePrefix.code.length := (List.getElem?_eq_some_iff.mp hb).1
      rw [ReducePrefix.layout.1] at lt
      have below : 0x400180 ≤ (ReducePrefix.entry 0x400000 + BitVec.ofNat 64 k).toNat ∧
          (ReducePrefix.entry 0x400000 + BitVec.ofNat 64 k).toNat < 0x400322 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (ReducePrefix.entry 0x400000).toNat = 0x400180 by rfl]
        omega
      change memory _ = _
      unfold memory
      rw [ite_eq_left below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), hb]; rfl
    · intro k b hb
      have lt : k < 20 := by
        have lt : k < Caller.code.length := (List.getElem?_eq_some_iff.mp hb).1
        exact lt
      have below : 0x400322 ≤ (site 0x400000 + BitVec.ofNat 64 k).toNat ∧
          (site 0x400000 + BitVec.ofNat 64 k).toNat < 0x400336 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (site 0x400000).toNat = 0x400322 by rfl]
        omega
      change memory _ = _
      unfold memory
      rw [ite_eq_right (by omega), ite_eq_left below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), hb]; rfl
    · intro k b hb
      have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hb).1
      rw [Kernel.layout.1] at lt
      have below : 0x400000 ≤ ((0x400000 : W) + BitVec.ofNat 64 k).toNat ∧
          ((0x400000 : W) + BitVec.ofNat 64 k).toNat < 0x400180 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x400000 : W).toNat = 4194304 by rfl]; omega
      change memory _ = _
      unfold memory
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left below, BitVec.add_comm,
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
      change memory (basis 0x400000 + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 j) = _
      unfold memory
      rw [addr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only
      rw [show (0x191360 + 16*i + j - 0x191360) / 16 = i by omega,
        show (0x191360 + 16*i + j - 0x191360) % 16 = j by omega]
    all_goals try unfold Apart
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ones 0x21000 (by decide) (by decide) (by decide)
  · rw [show weights ⟨reg, memory, entry 0x400000⟩ = 0x20000 by decide +kernel]
    exact ones 0x20000 (by decide) (by decide) (by decide)
  · exact ones 0x22000 (by decide) (by decide) (by decide)

end Hinoki.BuildRow
