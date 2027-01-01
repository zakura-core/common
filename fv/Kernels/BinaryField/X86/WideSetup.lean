import Kernels.BinaryField.X86.WideBlock

namespace Kernels.BinaryField.X86.Wide
open Isa Isa.Core Machine

def kept (r : Loc) := r ∉ [0,1,8,Loc.cf,Loc.of,Loc.zf,Loc.sf]
instance (r : Loc) : Decidable (kept r) := by unfold kept; infer_instance
def Stay (s t : State) := ∀ r : Loc, kept r → t.reg r = s.reg r

variable {s : State} {b : W} {I : Image}

theorem protected_kept {r : Loc} (h : Protected r) : kept r := by
  simp only [Protected,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem reg {u : Choices} {bmi : Bool} {a n : Nat} {es : List Event} {P : State → Prop}
    {sets : List (Loc × E)} {undef : List Loc} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (regs sets undef))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (update s (b + BitVec.ofNat 64 (a+n)) (u 0) sets undef)
       (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine Pcl.next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x inst hm pc rfl

private theorem untouched (f : Loc → W) (xs : List (Loc × W)) (r : Loc) (hr : kept r)
    (ok : ∀ p ∈ xs, ¬ kept p.1) : setAll f xs r = f r := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih =>
    rw [setAll,ih,ite_eq_right]
    · intro e
      exact ok p (by simp) (e ▸ hr)
    · exact fun q h => ok q (List.mem_cons_of_mem _ h)

def safeWrites (xs : List (Loc × E)) (us : List Loc) :=
  (xs.all fun p => decide (¬kept p.1)) && (us.all fun r => decide (¬kept r))

theorem regKeep {r : Loc} {nx : W} {u : Loc → W} {xs : List (Loc × E)} {us : List Loc}
    (ok : safeWrites xs us = true) (hr : kept r) :
    (update s nx u xs us).reg r = s.reg r := by
  simp only [safeWrites,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  apply untouched _ _ _ hr
  intro p h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ok.1 q hq
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ok.2 q hq

end Kernels.BinaryField.X86.Wide
