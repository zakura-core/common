import Dkt26Transfers

/-!
The local interface between the existing fold invariant and BEEP's
constrained pretenders. The commitment model supplies the row predicates.
-/

namespace Dkt26Model
open Dkt26Fold Fold15 Lean.Grind
variable {K I Row : Type} [Field K] [IsCharP K 2]

structure State (K I Row : Type) where
  indices : List I
  rows : List Row
  inputHit : (I → K) → (I → K) → Row → Bool
  outputHit : K → (I → K) → Row → Bool
  weights : I → K
  weightDiff : I → K
  target : K

structure Reply (K : Type) (samples : Nat) where
  response : Fin samples → K
  diff : Fin samples → K
  constant : K
  square : K

def State.equations {m : Nat} (s : State K I Row) (deep : Fin m → I → K)
    (reply : Reply K m) (x : K) : List (Equation I K) :=
  (lin s.weights s.weightDiff x, roundClaim reply.constant s.target reply.square x) ::
    (List.finRange m).map (fun i => (deep i, lin reply.response reply.diff x i))

def State.prior (s : State K I Row) (stage : Stage) (fold : Nat) : Prop :=
  ∃ lo hi, dot lo (lin s.weights s.weightDiff 0) s.indices +
      dot hi (lin s.weights s.weightDiff 1) s.indices = s.target ∧
    stage.agreementAt fold ≤ (s.rows.filter (s.inputHit lo hi)).length

/-- The two endpoint evaluations and the full round polynomial constrain
    the same pair of half-messages, as in BEEP Definition 3.2. -/
def State.constrained {m : Nat} (s : State K I Row) (deep : Fin m → I → K)
    (reply : Reply K m) (lo hi : I → K) : Prop :=
  (∀ j, dot lo (deep j) s.indices = reply.response j ∧
    dot hi (deep j) s.indices = lin reply.response reply.diff 1 j) ∧
  ∀ x, dot (lin lo (fun i => hi i - lo i) x) (lin s.weights s.weightDiff x) s.indices =
    roundClaim reply.constant s.target reply.square x

theorem endpoints {m : Nat} (s : State K I Row) (deep : Fin m → I → K)
    (reply : Reply K m) (lo hi : I → K) (constrained : s.constrained deep reply lo hi) :
    dot lo (lin s.weights s.weightDiff 0) s.indices +
      dot hi (lin s.weights s.weightDiff 1) s.indices = s.target := by
  have zero : lin lo (fun i => hi i - lo i) (0 : K) = lo := by
    funext i
    unfold lin
    grind
  have one : lin lo (fun i => hi i - lo i) (1 : K) = hi := by
    funext i
    unfold lin
    grind
  rw [← zero, constrained.2 0]
  rw [← one, constrained.2 1]
  unfold roundClaim
  grind

def State.lucky {m : Nat} (s : State K I Row) (stage : Stage) (fold : Nat)
    (deep : Fin m → I → K) (reply : Reply K m) (x : K) : Prop :=
  ∃ u, (∀ e ∈ s.equations deep reply x, dot u e.1 s.indices = e.2) ∧
    stage.agreementAt (fold + 1) ≤ (s.rows.filter (s.outputHit x u)).length

/-- Use the full set of output matches as the witness set in BEEP
    Definition 3.3. Agreement of the constrained pair is counted on
    its intersection with that set. -/
def State.pretender {m : Nat} (s : State K I Row) (stage : Stage) (fold : Nat)
    (deep : Fin m → I → K) (reply : Reply K m) (x : K) : Prop :=
  ∃ u, (∀ e ∈ s.equations deep reply x, dot u e.1 s.indices = e.2) ∧
    stage.agreementAt (fold + 1) ≤ (s.rows.filter (s.outputHit x u)).length ∧
    ¬ ∃ lo hi, s.constrained deep reply lo hi ∧
      (s.rows.filter (s.outputHit x u)).length - stage.raise ≤
        (s.rows.filter (fun r => s.outputHit x u r && s.inputHit lo hi r)).length

/-- A successful fold from a doomed input must be counted by the
    constrained-pretender event. The guard works with partial rows when
    both hit predicates count only defined rows. -/
theorem luckyIsPretender {m : Nat} (s : State K I Row) (stage : Stage) (fold : Nat)
    (deep : Fin m → I → K) (reply : Reply K m) (x : K) (doomed : ¬ s.prior stage fold)
    (lucky : s.lucky stage fold deep reply x) : s.pretender stage fold deep reply x := by
  obtain ⟨u, consistent, near⟩ := lucky
  refine ⟨u, consistent, near, ?_⟩
  intro witness
  obtain ⟨lo, hi, constrained, joint⟩ := witness
  apply doomed
  refine ⟨lo, hi, endpoints s deep reply lo hi constrained, ?_⟩
  have h := Fold15Rounds.filterLe s.rows
    (fun r => s.outputHit x u r && s.inputHit lo hi r) (s.inputHit lo hi)
    (by
      intro r _ hr
      rw [Bool.and_eq_true] at hr
      exact hr.2)
  have enough := Nat.sub_le_sub_right near stage.raise
  rw [inputAgreement stage fold] at enough
  exact Nat.le_trans enough (Nat.le_trans joint h)

noncomputable def State.pretenderCount (s : State K I Row) (f : Fold) (fold : Nat)
    (dom : List K) (deep : Fin f.samples → I → K) (reply : Reply K f.samples) : Nat := by
  classical
  exact (dom.filter (fun x => decide (s.pretender f.stage fold deep reply x))).length

/-- After a good DEEP draw, the actual unbatched fold predicate has at
    most the certified number of exceptional challenges. -/
theorem foldFromGoodDraw (s : State K I Row) (f : Fold) (fold : Nat)
    (valid : f.valid) (dom : List K) (deep : Fin f.samples → I → K)
    (replies : List (Reply K f.samples)) (reply : Reply K f.samples) (mem : reply ∈ replies)
    (good : exceptional f replies (fun d => s.pretenderCount f fold dom d) deep = false)
    (doomed : ¬ s.prior f.stage fold) :
    s.pretenderCount f fold dom deep reply ≤ 2 ^ f.stage.foldWork ∧
    ∀ draws : List K, draws.Sublist dom →
      (∀ x ∈ draws, s.lucky f.stage fold deep reply x) →
      draws.length ≤ 2 ^ f.stage.foldWork := by
  classical
  have bound : s.pretenderCount f fold dom deep reply ≤ 2 ^ f.stage.foldWork :=
    Nat.le_trans (countAfterGoodDraw f valid replies
      (fun d => s.pretenderCount f fold dom d) good mem) valid.2.2.1
  refine ⟨bound, ?_⟩
  intro draws sub lucky
  let pretender := fun x => decide (s.pretender f.stage fold deep reply x)
  have keep : draws.filter pretender = draws := List.filter_eq_self.mpr fun x hx =>
    decide_eq_true (luckyIsPretender s f.stage fold deep reply x doomed (lucky x hx))
  rw [← keep]
  exact Nat.le_trans (sub.filter pretender).length_le bound

/-- Outside the pretender and batching events, the successor has no
    witness at the raised agreement. The candidate list must contain
    every message that meets that threshold. -/
theorem batchPreservesDoomed {m : Nat} (s : State K I Row) (stage : Stage) (fold : Nat)
    (deep : Fin m → I → K) (reply : Reply K m) (x : K) (doomed : ¬ s.prior stage fold)
    (noPretender : ¬ s.pretender stage fold deep reply x)
    (candidates : List (I → K))
    (contains : ∀ u, stage.agreementAt (fold + 1) ≤
      (s.rows.filter (s.outputHit x u)).length → u ∈ candidates)
    (weights : List K)
    (good : batchBad s.indices (s.equations deep reply x) candidates weights = false) :
    ¬ ∃ u,
      dot u (combine (s.equations deep reply x) weights).1 s.indices =
        (combine (s.equations deep reply x) weights).2 ∧
      stage.agreementAt (fold + 1) ≤ (s.rows.filter (s.outputHit x u)).length := by
  intro witness
  obtain ⟨u, batched, near⟩ := witness
  have consistent := unbatch s.indices (s.equations deep reply x) candidates weights
    good u (contains u near) batched
  exact noPretender (luckyIsPretender s stage fold deep reply x doomed ⟨u, consistent, near⟩)

#print axioms luckyIsPretender
#print axioms foldFromGoodDraw
#print axioms batchPreservesDoomed

end Dkt26Model
