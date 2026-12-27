import Hinoki.AccumulateShifted
import Hinoki.Basis
import Spec.BasisTrace

/-! Specialize the machine theorem to the read-only bytes of the linked
TraceBasis. The four arrays in the general theorem reduce to three array
arguments and the certified constant in Spec.Basis. -/
namespace Hinoki.LinkedBasis
open Isa Isa.Core Machine AccumulateShifted

structure Valid (base target : W) (scratch : Nat) (s : State) : Prop
    extends toKernel : AccumulateShifted.Valid base target scratch s where
  table : Basis.snapshot (basis base) s.mem = Basis.image
  tableStack : Apart (basis base) 2064 (Copy.floor s scratch) (scratch+2088)
  tableOut : Apart (basis base) 2064 (s.reg 7) 2048

structure Result (base : W) (scratch : Nat) (s t : State) : Prop
    extends AccumulateShifted.Result base scratch s t where
  values : view t.mem (s.reg 7) =
    Spec.TracePacking.accumulate (view s.mem (s.reg 7)) (view s.mem (s.reg 6))
      Spec.Basis.dual (view s.mem (s.reg 2))
  table : Basis.snapshot (basis base) t.mem = Basis.image
  trace : ∀ i j : Fin 128,
    Spec.Basis.absoluteTrace (Spec.Basis.power i.val (view s.mem (basis base) j)) =
      if i = j then 1 else 0

variable {base target : W} {scratch : Nat} {s t : State}

theorem coordinates (h : Valid base target scratch s) (i j : Fin 128) :
    let p := basis base
    let mask := s.mem.word (p+2048) 16 1 ++ s.mem.word (p+2048) 16 0
    (Spec.Basis.power i.val (view s.mem p j) &&& mask).cpop.toNat % 2 = 1 ↔ i = j := by
  have mapped := Basis.mapped_iff.mp h.table
  dsimp only
  rw [Basis.view_eq mapped, Basis.mask_eq mapped]
  exact Spec.Basis.duality i j

theorem trace (h : Valid base target scratch s) (i j : Fin 128) :
    Spec.Basis.absoluteTrace (Spec.Basis.power i.val (view s.mem (basis base) j)) =
      if i = j then 1 else 0 := by
  rw [Basis.view_eq (Basis.mapped_iff.mp h.table), Spec.Basis.absolute_eq]
  simp only [Spec.Basis.duality]

private theorem finish (h : Valid base target scratch s)
    (r : AccumulateShifted.Result base scratch s t) : Result base scratch s t := by
  refine ⟨r, by rw [r.output, Basis.view_eq (Basis.mapped_iff.mp h.table)], ?_, trace h⟩
  apply Basis.mapped_iff.mpr
  intro i hi
  rw [← Basis.mapped_iff.mp h.table i hi, Mem.bytes, Mem.bytes]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have bound : (basis base).toNat + 2064 ≤ 2^64 := by
    have := h.basisBefore
    rw [basis, BitVec.toNat_sub, show (0x26eca0 : W).toNat = 0x26eca0 by rfl]
    omega
  have stack := h.tableStack
  have out := h.tableOut
  rw [Abi.add_ofNat]
  unfold Apart at stack out
  apply r.frame <;> rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem correct (bmi1 : Bool) (h : Valid base target scratch s) (u : Choices) :
    ∃ v c, Scan.run bmi1 11 u s = some (c, Entry.beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (body base s).length + 7) u' w =
          some (t, afterEvents base s w) ∧ Result base scratch s t := by
  obtain ⟨v, c, run, p, call, args, possible, tail⟩ :=
    AccumulateShifted.correct bmi1 h.toKernel u
  refine ⟨v, c, run, p, call, args, possible, ?_⟩
  intro w ret u'
  obtain ⟨t, steps, result⟩ := tail w ret u'
  exact ⟨t, steps, finish h result⟩

end Hinoki.LinkedBasis
