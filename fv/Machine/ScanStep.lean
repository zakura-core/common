import Machine.Scan

/-! Single steps in either CPU mode for instructions with no F3 prefix. -/
namespace Machine.Scan
open Isa Isa.Core

def Decodes (I : Image) (a n : Nat) (μ : Micro) : Prop :=
  decode I a = some (μ, n) ∧ I.bytes[a]?.any (· != 0xf3)

instance (I : Image) (a n : Nat) (μ : Micro) : Decidable (Decodes I a n μ) := by
  unfold Decodes
  infer_instance

theorem atOffset (bmi1 : Bool) {I : Image} {base : W} {a n : Nat}
    {s t : State} {e : Event} {u : Loc → W} {μ : Micro}
    (x : I.a64 = false) (d : Decodes I a n μ)
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (go : μ.step (fun _ => 0) (base + BitVec.ofNat 64 (a+n)) u s = some (t,e)) :
    step bmi1 u s = some (t,[e]) := by
  obtain ⟨b, hb, ne⟩ := (Option.any_eq_true _ _).mp d.2
  have first : s.mem s.rip ≠ 0xf3 := by
    rw [pc, hm a b hb]
    exact bne_iff_ne.mp ne
  rw [step, ite_eq_right (fun bad => first bad.2)]
  exact Indirect.ordinary ((stepAt x d.1 hm pc u).trans go)

end Machine.Scan
