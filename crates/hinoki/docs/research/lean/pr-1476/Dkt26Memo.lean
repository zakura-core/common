import MerkleOracle

/-! Adaptive digest accounting for the BEEP opening. -/

namespace Dkt26Memo

open MerkleOracle OracleRounds

variable {P A : Type}

/-- The sum of the memo lengths before `t` fresh draws from an empty memo. -/
def triangle : Nat → Nat
  | 0 => 0
  | t + 1 => triangle t + t

theorem triangle_eq (t : Nat) : triangle t = t * (t - 1) / 2 := by
  have twice : 2 * triangle t = t * (t - 1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      cases t with
      | zero => rfl
      | succ k =>
        change 2 * triangle (k + 1) = (k + 1) * k at ih
        change 2 * (triangle (k + 1) + (k + 1)) = (k + 2) * (k + 1)
        calc
          _ = (k + 1) * k + 2 * (k + 1) := by rw [Nat.mul_add, ih]
          _ = (k + 1) * (k + 2) := by rw [Nat.mul_comm 2 (k + 1), ← Nat.mul_add]
          _ = _ := Nat.mul_comm _ _
  rw [← twice]
  omega

theorem triangle_mono {t T : Nat} (h : t ≤ T) : triangle t ≤ triangle T := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private def budget (α β size t : Nat) : Nat :=
  (α + β * size) * t + β * triangle t

private theorem budget_mono (α β size t : Nat) :
    budget α β size t ≤ budget α β size (t + 1) := by
  simp only [budget, triangle, Nat.mul_succ, Nat.mul_add]
  omega

private theorem budget_step (α β size t : Nat) :
    α + β * size + budget α β (size + 1) t = budget α β size (t + 1) := by
  simp only [budget, triangle, Nat.mul_succ, Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm β t]
  ac_rfl

/-- Charge a fresh draw against its preceding memo. A cache hit charges zero. -/
private theorem costWithin [DecidableEq P] (e : List (P × A) → P → Nat) (α β : Nat)
    (bound : ∀ m p, e m p ≤ α + β * m.length)
    (s : Strat P A) (t : Nat) (within : Within s t) (memo : List (P × A)) (tape : List A) :
    costM e s memo tape ≤ budget α β memo.length t := by
  induction within generalizing memo tape with
  | done t => exact Nat.zero_le _
  | ask p k t _ ih =>
    cases cached : look memo p with
    | some a =>
      rw [costMSome e p k memo tape a cached]
      exact Nat.le_trans (ih a memo tape) (budget_mono α β memo.length t)
    | none =>
      cases tape with
      | nil =>
        rw [costMNil e p k memo cached]
        exact Nat.zero_le _
      | cons a rest =>
        rw [costMCons e p k memo a rest cached, ← budget_step]
        exact Nat.add_le_add (bound memo p) (ih a ((p, a) :: memo) rest)

/-- The adaptive counting theorem with a certified sum of fresh-draw charges. -/
theorem memoPathBound [DecidableEq P] (ans : List A) (step : List (P × A) → P → A → Bool)
    (c : Nat) (e : List (P × A) → P → Nat)
    (localBound : ∀ m p, c * (ans.filter (step m p)).length ≤ e m p * ans.length)
    (s : Strat P A) (n B : Nat)
    (pathBound : ∀ tape ∈ seqs ans n, costM e s [] tape ≤ B) :
    c * ((seqs ans n).filter (fun t => anyStep step (run s [] t))).length ≤
      B * (seqs ans n).length := by
  have h := memoFrom ans step c e localBound s [] n
  simp only [anyStep, Bool.false_eq_true, if_false, Nat.zero_add] at h
  have bound := sumLe (seqs ans n) _ _ pathBound
  rw [sumConst, Nat.mul_comm] at bound
  exact Nat.le_trans h bound

/-- Read the charges from a memo in reverse chronological order. -/
def memoCharge (e : List (P × A) → P → Nat) : List (P × A) → Nat
  | [] => 0
  | (p, _) :: m => e m p + memoCharge e m

theorem memoChargeRun [DecidableEq P] (e : List (P × A) → P → Nat)
    (s : Strat P A) (m : List (P × A)) (tape : List A) :
    memoCharge e (run s m tape) = costM e s m tape + memoCharge e m := by
  induction s generalizing m tape with
  | done => simp only [run, costM, Nat.zero_add]
  | ask p k ih =>
    cases h : look m p with
    | some a => rw [runSome p k m tape a h, costMSome e p k m tape a h, ih]
    | none =>
      cases tape with
      | nil => rw [runNil p k m h, costMNil e p k m h, Nat.zero_add]
      | cons a rest =>
        rw [runCons p k m a rest h, costMCons e p k m a rest h, ih]
        simp only [memoCharge]
        omega

theorem costMConst [DecidableEq P] (e : P → Nat)
    (s : Strat P A) (m : List (P × A)) (tape : List A) :
    costM (fun _ q => e q) s m tape = cost e s m tape := by
  induction s generalizing m tape with
  | done => rfl
  | ask p k ih =>
    cases h : look m p with
    | some a => rw [costMSome _ p k m tape a h, costSome e p k m tape a h, ih]
    | none =>
      cases tape with
      | nil => rw [costMNil _ p k m h, costNil e p k m h]
      | cons a rest => rw [costMCons _ p k m a rest h, costCons e p k m a rest h, ih]

/-- With a support without repeats, count each distinct eligible target once. -/
theorem cleanBoundByTargets [DecidableEq P] [DecidableEq A] (ans : List A)
    (mentions : P → List A) (s : Strat P A) (n B : Nat)
    (pathBound : ∀ tape ∈ seqs ans n,
      costM (fun m p => (ans.filter (cleanStep mentions m p)).length) s [] tape ≤ B) :
    ans.length * ((seqs ans n).filter
      (fun t => anyStep (cleanStep mentions) (run s [] t))).length ≤ B * (seqs ans n).length :=
  memoPathBound ans (cleanStep mentions) ans.length
    (fun m p => (ans.filter (cleanStep mentions m p)).length)
    (fun _ _ => Nat.le_of_eq (Nat.mul_comm _ _)) s n B pathBound

/-- Tighten the uniform cap within the existing ideal digest-oracle model. -/
theorem cleanBoundTriangular [DecidableEq P] [DecidableEq A] (ans : List A) (nd : ans.Nodup)
    (mentions : P → List A) (μ : Nat) (cap : ∀ p, (mentions p).length ≤ μ)
    (s : Strat P A) (T : Nat) (within : Within s T) (n : Nat) :
    ans.length * ((seqs ans n).filter
      (fun t => anyStep (cleanStep mentions) (run s [] t))).length ≤
      (T * μ + (μ + 1) * (T * (T - 1) / 2)) * (seqs ans n).length := by
  refine memoPathBound ans (cleanStep mentions) ans.length
    (fun m _ => μ + (μ + 1) * m.length) ?_ s n _ ?_
  · intro m p
    have le := Nat.le_trans (filterMem ans nd (targets mentions m p))
      (targetsLen mentions μ cap m p)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ le
  · intro tape _
    have le := costWithin (fun (m : List (P × A)) (_ : P) => μ + (μ + 1) * m.length)
      μ (μ + 1) (fun _ _ => Nat.le_refl _) s T within [] tape
    simpa [budget, triangle_eq, Nat.mul_comm μ T] using le

#print axioms cleanBoundByTargets
#print axioms cleanBoundTriangular

end Dkt26Memo
