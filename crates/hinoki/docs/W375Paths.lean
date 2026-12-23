/-
  Count the public eligibility decisions on simulator tapes. The fresh
  experiment draws the eight folds independently after fixing a mixer.
  This is an ideal field experiment, not a distribution claim about an XOF.
  In particular no paths are removed by conditioning on successful openings.
-/
import W375Opening
open Lean.Grind
namespace Layer.Opening
open Joint Coverage
variable {F : Type} [Field F] [IsCharP F 2]

def tapes (s : List F) : Nat → List (List F)
| 0 => [[]]
| n+1 => s.flatMap fun x => (tapes s n).map (x :: ·)

omit [Field F] [IsCharP F 2] in
theorem flatBound {A B : Type} (s : List A) (f : A → List B) (n : Nat)
    (h : ∀ a, (f a).length ≤ n) : (s.flatMap f).length ≤ s.length * n := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h a
    omega

omit [Field F] [IsCharP F 2] in
theorem tapeCount (s : List F) (n : Nat) : (tapes s n).length = s.length ^ n := by
  induction n with
  | zero => simp [tapes]
  | succ n ih =>
    rw [tapes,Nat.pow_succ',List.length_flatMap]
    have aux (l : List F) (k : Nat) : (l.map fun _ => k).sum = l.length * k := by
      induction l with
      | nil => simp
      | cons x l h => simp only [List.map_cons,List.sum_cons,List.length_cons,h,Nat.succ_mul]; omega
    simp only [List.length_map,ih,aux]

omit [Field F] [IsCharP F 2] in
theorem tapeLength (s : List F) (n : Nat) (xs : List F) (h : xs ∈ tapes s n) :
    xs.length = n := by
  induction n generalizing xs with
  | zero => simp [tapes] at h; simp [h]
  | succ n ih =>
    rw [tapes] at h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
    simp [ih ys hy]

-- A fixed prediction can pick at most one branch, with all its suffixes.
omit [Field F] [IsCharP F 2] in
theorem oneBranch [DecidableEq F] (s : List F) (nd : s.Nodup) (v : F)
    (tail : List (List F)) (test : List F → Bool)
    (hit : ∀ x xs, test (x::xs) = true → x = v) :
    ((s.flatMap fun x => tail.map (x :: ·)).filter test).length ≤ tail.length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.filter_append,List.length_append]
    by_cases e : x = v
    · have none : ((s.flatMap fun a => tail.map (a :: ·)).filter test) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        obtain ⟨m,t⟩ := List.mem_filter.mp hl
        obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp m
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp h
        exact fresh ((e.trans (hit y ys t).symm).symm ▸ hy)
      rw [none,List.length_nil,Nat.add_zero]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · have none : ((tail.map (x :: ·)).filter test) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        obtain ⟨m,t⟩ := List.mem_filter.mp hl
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp m
        exact e (hit x ys t)
      rw [none,List.length_nil,Nat.zero_add]; exact ih nodup

omit [IsCharP F 2] in
theorem predict [DecidableEq F] (s : List F) (nd : s.Nodup) (n i : Nat) (hi : i ≤ n)
    (f : List F → F) (test : List F → Bool)
    (hit : ∀ xs, test xs = true → xs[i]?.getD 0 = f (xs.take i)) :
    ((tapes s (n+1)).filter test).length ≤ s.length ^ n := by
  induction i generalizing n f test with
  | zero =>
    rw [tapes]
    apply Nat.le_trans (oneBranch s nd (f []) _ test (by
      intro x xs h; simpa using hit (x::xs) h))
    exact Nat.le_of_eq (tapeCount _ _)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tapes,List.filter_flatMap,Nat.pow_succ']
      apply flatBound
      intro x
      rw [List.filter_map,List.length_map]
      apply ih n (by omega) (fun ys => f (x::ys))
      intro xs t
      simpa using hit (x::xs) t

def fresh (a : Alphabet F) (m : Mixer Data F) :=
  (tapes a.elems 8).map (Sample.mk m)

omit [IsCharP F 2] in
theorem freshGuess (a : Alphabet F) (m : Mixer Data F) :
    GuessBound (fresh a m) (a.elems.length ^ 7) := by
  classical
  intro i hi f
  unfold count fresh
  rw [List.filter_map,List.length_map]
  apply predict _ a.nd 7 i (by omega) (f m)
  intro xs h
  exact of_decide_eq_true h

open scoped Classical in
theorem freshFinal (a : Alphabet F) (size : a.elems.length = 2^128)
    (m : Mixer Data F) (legal : Legal m) :
    2^117 * count (fresh a m) (fun p => ¬Full (stage p.mixer p.draws 0)) ≤
      (fresh a m).length := by
  apply uniformExample a _ _ _ (freshGuess a m)
  · rw [← size,fresh,List.length_map,tapeCount,← Nat.pow_succ']; exact Nat.le_refl _
  · intro p hp
    obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hp
    exact ⟨legal,tapeLength _ _ _ h⟩

variable {E T : Type} [DecidableEq F]

-- Keep multiplicities, even when two simulator tapes give the same view.
def views (u : Uniform F) (es : List E) (env : Surrounding E Data F T) :=
  es.flatMap fun e => u.coins.map fun c => (e,simulate (env.setup e) c)

omit [Field F] [IsCharP F 2] in
theorem flatScale {A B : Type} (xs : List A) (f : A → List B)
    (bad : B → Prop) (k : Nat)
    (h : ∀ x ∈ xs, k * count (f x) bad ≤ (f x).length) :
    k * count (xs.flatMap f) bad ≤ (xs.flatMap f).length := by
  classical
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [count,List.flatMap_cons,List.filter_append,List.length_append,Nat.mul_add] at *
    omega

omit [IsCharP F 2] in
theorem badCount (u : Uniform F) (es : List E) (env : Surrounding E Data F T) :
    badPaths u es env =
      count (views u es env) (fun t => env.good t.1 t.2 ≠ true) := by
  classical
  induction es with
  | nil => simp [badPaths,across,count,views]
  | cons x xs ih =>
    simp only [badPaths,across,views,count,List.flatMap_cons,List.filter_append,List.length_append,
      List.map_cons,List.sum_cons,List.filter_map,List.length_map,hits] at *
    rw [ih]
    congr 2
    apply List.filter_congr
    intro c _
    simp

omit [IsCharP F 2] in
theorem viewCount (u : Uniform F) (es : List E) (env : Surrounding E Data F T) :
    (views u es env).length = es.length * u.coins.length := by
  induction es with
  | nil => simp [views]
  | cons x xs ih =>
    simp only [views,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega

open scoped Classical in
omit [IsCharP F 2] [DecidableEq F] in
theorem partitionLoss {A : Type} (l : List A) (s : A → Sample F) (bad : A → Prop) :
    count l bad ≤ count (l.map s) (fun t => ¬Full (stage t.mixer t.draws 0)) +
      count l (fun t => Full (stage (s t).mixer (s t).draws 0) ∧ bad t) := by
  classical
  induction l with
  | nil => simp [count]
  | cons x xs ih =>
    by_cases h : Full (stage (s x).mixer (s x).draws 0) <;>
      by_cases b : bad x <;> simp [count,h,b] at ih ⊢ <;> omega

def sampleOf (env : Surrounding E Data F T) (draws : E → View Data F → List F)
    (t : E × View Data F) : Sample F :=
  ⟨(env.setup t.1).mixer,draws t.1 t.2⟩

-- The public test may still fail even if all final coordinates can be
-- prescribed. Count those paths separately, with the original probabilities.
noncomputable def remaining (u : Uniform F) (es : List E) (env : Surrounding E Data F T)
    (draws : E → View Data F → List F) :=
  count (views u es env) fun t =>
    Full (stage (env.setup t.1).mixer (draws t.1 t.2) 0) ∧ env.good t.1 t.2 ≠ true

-- Only the marginal on mixer and folds must be fresh. Query positions,
-- DEEP points and all other disclosures may be correlated with that pair.
theorem freshLoss (u : Uniform F) (es : List E) (env : Surrounding E Data F T)
    (draws : E → View Data F → List F) (a : Alphabet F) (size : a.elems.length = 2^128)
    (ms : List (Mixer Data F)) (legal : ∀ m ∈ ms, Legal m)
    (dist : ((views u es env).map (sampleOf env draws)).Perm (ms.flatMap (fresh a))) :
    badPaths u es env ≤ (es.length * u.coins.length) / 2^117 + remaining u es env draws := by
  classical
  rw [badCount]
  apply Nat.le_trans (partitionLoss _ (sampleOf env draws) _)
  refine Nat.add_le_add ?_ (Nat.le_refl _)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^117)).2
  rw [Nat.mul_comm,← viewCount u es env,← List.length_map (f := sampleOf env draws),
    dist.length_eq]
  unfold count
  rw [(dist.filter _).length_eq]
  exact flatScale ms (fresh a) _ _ (fun m h => freshFinal a size m (legal m h))

open Transport

-- A common denominator is required to interpret counts as probabilities.
-- The bound keeps both external game changes and the unresolved joint term.
theorem jointFresh {W : Type} (b : Basis F) (law : ∀ x, b.tr x = partialTrace x 128)
    (u : Uniform F) (es : List E) (env : Surrounding E Data F T)
    (path : E → View Data F → Path Data F) (w : W → E → Secret Data F)
    (actual ideal : W → List T) (authLoss restLoss : Nat)
    (positive : 0 < es.length * u.coins.length)
    (sizes : ∀ i, (actual i).length = es.length * u.coins.length ∧
      (ideal i).length = es.length * u.coins.length)
    (inputs : ∀ i e v, Reachable u (env.setup e) v →
      (checkedEnv b env path).good e v = true →
      ∃ h A B, Inputs b (env.setup e) (w i e) v (path e v) h A B)
    (auth : ∀ i test, Near (hits (actual i) test) (hits (ideal i) test) authLoss)
    (rest : ∀ i test, Near (hits (ideal i) test) (hybrid u es env (w i) test) restLoss)
    (draws : E → View Data F → List F) (a : Alphabet F) (size : a.elems.length = 2^128)
    (ms : List (Mixer Data F)) (legal : ∀ m ∈ ms, Legal m)
    (dist : ((views u es env).map (sampleOf env draws)).Perm (ms.flatMap (fresh a))) :
    0 < (simulator u es env).length ∧
    ∀ i, (simulator u es env).length = (actual i).length ∧
      ∀ test, Near (hits (actual i) test) (hits (simulator u es env) test)
        (authLoss + restLoss + (es.length * u.coins.length) / 2^117 +
          remaining u es (checkedEnv b env path) draws) := by
  rw [simSize]
  refine ⟨positive,fun i => ⟨(sizes i).1.symm,?_⟩⟩
  intro test
  have h := checkedJoint b law u es env path w actual ideal authLoss restLoss inputs auth rest i test
  have f := freshLoss u es (checkedEnv b env path) draws a size ms legal dist
  unfold Near at *
  omega

#print axioms freshGuess
#print axioms freshFinal
#print axioms jointFresh
end Layer.Opening
