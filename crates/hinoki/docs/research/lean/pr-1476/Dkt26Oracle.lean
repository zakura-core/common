import Dkt26Memo
import Dkt26Sound

/-!
Work, challenge, and digest requests share a tape of independent pairs.
The events use the first coordinate at work and challenge keys and the
second coordinate at digest keys. The bound holds even if the strategy
sees both coordinates. Every request records its named references in
chronological order.
-/

namespace Dkt26Oracle

open OracleRounds MerkleOracle Dkt26Memo

variable {P D A H : Type}

/-- The side tag selects work or challenge at a protocol point. For digest
requests it is part of the key; a verifier embedding can fix it to `false`. -/
abbrev Point (P D : Type) := (P ⊕ D) × Bool

abbrev Memo (P D A H : Type) := List (Point P D × (A × H))

/-- The typed interface exposes only the requested coordinate. -/
inductive Strategy (P D A H : Type) where
  | done
  | work (p : P) (next : A → Strategy P D A H)
  | challenge (p : P) (next : A → Strategy P D A H)
  | digest (d : D) (next : H → Strategy P D A H)

def Strategy.joint : Strategy P D A H → Strat (Point P D) (A × H)
  | .done => .done
  | .work p next => .ask (.inl p, false) fun a => (next a.1).joint
  | .challenge p next => .ask (.inl p, true) fun a => (next a.1).joint
  | .digest d next => .ask (.inr d, false) fun a => (next a.2).joint

/-- The number of fresh draws of each kind recorded in a memo. -/
def digestCount (m : Memo P D A H) : Nat :=
  sumN m fun q => match q.1.1 with
    | .inl _ => 0
    | .inr _ => 1

def protocolCount (m : Memo P D A H) : Nat :=
  sumN m fun q => match q.1.1 with
    | .inl _ => 1
    | .inr _ => 0

def workCount (m : Memo P D A H) : Nat :=
  sumN m fun q => match q.1 with
    | (.inl _, false) => 1
    | _ => 0

def challengeCount (m : Memo P D A H) : Nat :=
  sumN m fun q => match q.1 with
    | (.inl _, true) => 1
    | _ => 0

theorem protocolCount_eq (m : Memo P D A H) :
    protocolCount m = workCount m + challengeCount m := by
  unfold protocolCount workCount challengeCount
  rw [← sumAdd]
  congr 1
  funext q
  obtain ⟨⟨p, side⟩, _⟩ := q
  cases p <;> cases side <;> rfl

/-- At a protocol request only named references enter the digest history. -/
def history (mentionsP : P → List H) (mentionsD : D → List H) (m : Memo P D A H) : List H :=
  m.flatMap fun q => match q.1.1 with
    | .inl p => mentionsP p
    | .inr d => q.2.2 :: mentionsD d

/-- A fresh digest collides with an earlier output or hits a named reference. -/
def digestStep [DecidableEq H] (mentionsP : P → List H) (mentionsD : D → List H)
    (m : Memo P D A H) (q : Point P D) (a : A × H) : Bool :=
  match q.1 with
  | .inl _ => false
  | .inr d => decide (a.2 ∈ mentionsD d ++ history mentionsP mentionsD m)

private theorem historyLen (mentionsP : P → List H) (mentionsD : D → List H)
    (μ ν : Nat) (capP : ∀ p, (mentionsP p).length ≤ ν) (capD : ∀ d, (mentionsD d).length ≤ μ)
    (m : Memo P D A H) :
    (history mentionsP mentionsD m).length ≤ (μ + 1) * digestCount m + ν * protocolCount m := by
  induction m with
  | nil => simp [history, digestCount, protocolCount, sumN]
  | cons q m ih =>
    unfold history at ih ⊢
    unfold digestCount protocolCount at ih ⊢
    rw [List.flatMap_cons, List.length_append, sumCons, sumCons]
    cases q.1.1 with
    | inl p =>
      have h := capP p
      simp only [Nat.zero_add, Nat.mul_add, Nat.mul_one]
      omega
    | inr d =>
      have h := capD d
      simp only [List.length_cons, Nat.zero_add, Nat.mul_add, Nat.mul_one]
      omega

private theorem filterFst (ua : List A) (ha : List H) (f : A → Bool) :
    ((pairs ua ha).filter (fun a => f a.1)).length = (ua.filter f).length * ha.length := by
  simpa only [Bool.and_true, filterAll] using gateCount ua ha f (fun _ => true)

private theorem filterSnd (ua : List A) (ha : List H) (f : H → Bool) :
    ((pairs ua ha).filter (fun a => f a.2)).length = ua.length * (ha.filter f).length := by
  simpa only [Bool.true_and, filterAll] using gateCount ua ha (fun _ => true) f

/-- The exact number of eligible digest targets when the support is duplicate-free. -/
def digestCharge [DecidableEq H] (ha : List H) (mentionsP : P → List H) (mentionsD : D → List H)
    (m : Memo P D A H) (q : Point P D) : Nat :=
  match q.1 with
  | .inl _ => 0
  | .inr d => (ha.filter (fun h => decide (h ∈ mentionsD d ++ history mentionsP mentionsD m))).length

/-- Adaptive digest bound with an arbitrary certified sum of distinct target counts. -/
theorem digestBoundByTargets [DecidableEq P] [DecidableEq D] [DecidableEq H]
    (ua : List A) (ha : List H) (mentionsP : P → List H) (mentionsD : D → List H)
    (s : Strat (Point P D) (A × H)) (n B : Nat)
    (pathBound : ∀ tape ∈ seqs (pairs ua ha) n, costM (digestCharge ha mentionsP mentionsD)
      s [] tape ≤ B) :
    ha.length * ((seqs (pairs ua ha) n).filter
      (fun t => anyStep (digestStep mentionsP mentionsD) (run s [] t))).length ≤
      B * (seqs (pairs ua ha) n).length := by
  refine memoPathBound (pairs ua ha) (digestStep mentionsP mentionsD) ha.length
    (digestCharge ha mentionsP mentionsD) ?_ s n B pathBound
  intro m q
  obtain ⟨point, side⟩ := q
  cases point with
  | inl p =>
    change ha.length * ((pairs ua ha).filter (fun _ => false)).length ≤ 0 * (pairs ua ha).length
    simp only [filterNone, Nat.mul_zero, Nat.zero_mul, Nat.le_refl]
  | inr d =>
    let f := fun h => decide (h ∈ mentionsD d ++ history mentionsP mentionsD m)
    change ha.length * ((pairs ua ha).filter (fun a => f a.2)).length ≤
      (ha.filter f).length * (pairs ua ha).length
    rw [filterSnd, pairSize]
    apply Nat.le_of_eq
    ac_rfl

/-- Uniform digest target budget with separate fresh digest and protocol counts. -/
def digestBudget (μ ν digests protocols : Nat) : Nat :=
  (μ + ν * protocols) * digests + (μ + 1) * triangle digests

private theorem digestBudgetMono {μ ν d d' p p' : Nat} (hd : d ≤ d') (hp : p ≤ p') :
    digestBudget μ ν d p ≤ digestBudget μ ν d' p' :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left ν hp) μ) hd)
    (Nat.mul_le_mul_left _ (triangle_mono hd))

private theorem digestChargeBound [DecidableEq H] (ha : List H) (nd : ha.Nodup)
    (mentionsP : P → List H) (mentionsD : D → List H)
    (μ ν : Nat) (capP : ∀ p, (mentionsP p).length ≤ ν) (capD : ∀ d, (mentionsD d).length ≤ μ)
    (m : Memo P D A H) :
    memoCharge (digestCharge ha mentionsP mentionsD) m ≤
      digestBudget μ ν (digestCount m) (protocolCount m) := by
  induction m with
  | nil => simp [memoCharge, digestBudget, digestCount, protocolCount, sumN, triangle]
  | cons q m ih =>
    have hc : digestCount (q :: m) =
        (match q.1.1 with | .inl _ => 0 | .inr _ => 1) + digestCount m := rfl
    have hp : protocolCount (q :: m) =
        (match q.1.1 with | .inl _ => 1 | .inr _ => 0) + protocolCount m := rfl
    rw [hc, hp]
    cases hq : q.1.1 with
    | inl p =>
      simp only [memoCharge, digestCharge, hq, Nat.zero_add]
      exact Nat.le_trans ih (digestBudgetMono (Nat.le_refl _) (by omega))
    | inr d =>
      have h := filterMem ha nd (mentionsD d ++ history mentionsP mentionsD m)
      rw [List.length_append] at h
      have hh := historyLen mentionsP mentionsD μ ν capP capD m
      have hd := capD d
      simp only [memoCharge, digestCharge, hq, Nat.zero_add]
      rw [Nat.add_comm 1 (digestCount m)]
      simp only [digestBudget, triangle, Nat.mul_succ, Nat.mul_add] at ih ⊢
      omega

theorem digestBound [DecidableEq P] [DecidableEq D] [DecidableEq H]
    (ua : List A) (ha : List H) (nd : ha.Nodup)
    (mentionsP : P → List H) (mentionsD : D → List H)
    (μ ν : Nat) (capP : ∀ p, (mentionsP p).length ≤ ν) (capD : ∀ d, (mentionsD d).length ≤ μ)
    (s : Strat (Point P D) (A × H)) (n digests protocols : Nat)
    (digestLimit : ∀ t ∈ seqs (pairs ua ha) n, digestCount (run s [] t) ≤ digests)
    (protocolLimit : ∀ t ∈ seqs (pairs ua ha) n, protocolCount (run s [] t) ≤ protocols) :
    ha.length * ((seqs (pairs ua ha) n).filter
      (fun t => anyStep (digestStep mentionsP mentionsD) (run s [] t))).length ≤
      digestBudget μ ν digests protocols * (seqs (pairs ua ha) n).length := by
  apply digestBoundByTargets ua ha mentionsP mentionsD s n
  intro t ht
  have localBound := digestChargeBound ha nd mentionsP mentionsD μ ν capP capD (run s [] t)
  rw [memoChargeRun] at localBound
  exact Nat.le_trans (by simpa only [memoCharge, Nat.add_zero] using localBound)
    (digestBudgetMono (digestLimit t ht) (protocolLimit t ht))

private def protocolGate (gated : P → Bool) : P ⊕ D → Bool
  | .inl p => gated p
  | .inr _ => false

private def protocolTest (f : P → A → Bool) : P ⊕ D → A × H → Bool
  | .inl p, a => f p a.1
  | .inr _, _ => false

def protocolWeight (e : P → Nat) : P ⊕ D → Nat
  | .inl p => e p
  | .inr _ => 0

/-- Digest keys cannot register a work or challenge error. -/
def protocolError [DecidableEq P] [DecidableEq D]
    (gated : P → Bool) (pass err : P → A → Bool) (m : Memo P D A H) : Bool :=
  OracleSides.errL (protocolGate gated) (protocolTest pass) (protocolTest err) m

def protocolErrorAt [DecidableEq P] [DecidableEq D]
    (gated : P → Bool) (pass err : P → A → Bool) (m : Memo P D A H) (p : P) : Bool :=
  OracleSides.errP (protocolGate gated) (protocolTest pass) (protocolTest err) m (.inl p)

theorem protocolErrorAt_eq [DecidableEq P] [DecidableEq D]
    (gated : P → Bool) (pass err : P → A → Bool) (m : Memo P D A H) (p : P) :
    protocolErrorAt gated pass err m p =
      if gated p then
        match look m (.inl p, false), look m (.inl p, true) with
        | some w, some a => pass p w.1 && err p a.1
        | _, _ => false
      else
        match look m (.inl p, true) with
        | some a => err p a.1
        | none => false := by
  unfold protocolErrorAt OracleSides.errP
  cases look m (.inl p, false) <;> cases look m (.inl p, true) <;>
    simp only [protocolGate, protocolTest]

theorem protocolError_iff [DecidableEq P] [DecidableEq D]
    (gated : P → Bool) (pass err : P → A → Bool) (m : Memo P D A H) :
    protocolError gated pass err m = true ↔
      ∃ p side a, ((.inl p, side), a) ∈ m ∧ protocolErrorAt gated pass err m p = true := by
  simp only [protocolError, OracleSides.errL, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨p, side⟩, a⟩, present, error⟩
    cases p with
    | inl p => exact ⟨p, side, a, present, error⟩
    | inr d =>
      cases h : look m (.inr d, true) <;>
        simp [OracleSides.errP, protocolGate, protocolTest, h] at error
  · rintro ⟨p, side, a, present, error⟩
    exact ⟨((.inl p, side), a), present, error⟩

private theorem weightedCharge [DecidableEq P] [DecidableEq D]
    (e : P → Nat) (s : Strat (Point P D) (A × H)) (t : List (A × H)) :
    cost (fun q => protocolWeight e q.1) s [] t =
      sumN (run s [] t) (fun q => protocolWeight e q.1.1) := by
  let w : Point P D → Nat := fun q => protocolWeight e q.1
  have sumEq (m : Memo P D A H) :
      memoCharge (fun _ q => w q) m = sumN m (fun q => w q.1) := by
    induction m with
    | nil => rfl
    | cons q m ih => rw [memoCharge, sumCons, ih]
  have h := memoChargeRun (fun _ q => w q) s [] t
  rw [sumEq, costMConst] at h
  simp only [memoCharge, Nat.add_zero] at h
  exact h.symm

/-- A work or challenge side costs the weight of its protocol point.
Digest draws carry zero protocol cost on the same adaptive tape. -/
theorem protocolBoundByWeights [DecidableEq P] [DecidableEq D]
    (ua : List A) (ha : List H) (gated : P → Bool) (pass err : P → A → Bool) (C : Nat)
    (e : P → Nat)
    (work : ∀ p, gated p = true →
      C * ((ua.filter (pass p)).length * (ua.filter (err p)).length) ≤
        e p * (ua.length * ua.length))
    (plain : ∀ p, gated p = false →
      C * (ua.filter (err p)).length ≤ e p * ua.length)
    (s : Strat (Point P D) (A × H)) (n W : Nat)
    (pathBound : ∀ t ∈ seqs (pairs ua ha) n,
      sumN (run s [] t) (fun q => protocolWeight e q.1.1) ≤ W) :
    C * ((seqs (pairs ua ha) n).filter
      (fun t => protocolError gated pass err (run s [] t))).length ≤
      W * (seqs (pairs ua ha) n).length := by
  let ans := pairs ua ha
  have h := OracleSides.sidesCost ans (protocolGate gated) (protocolTest pass)
    (protocolTest err) C (protocolWeight e) ?_ ?_ s n
  · have total := sumLe (seqs ans n) (fun t => cost (fun q => protocolWeight e q.1) s [] t)
      (fun _ => W) (fun t ht => by
        change cost (fun q => protocolWeight e q.1) s [] t ≤ W
        rw [weightedCharge]
        exact pathBound t ht)
    rw [sumConst, Nat.mul_comm] at total
    exact Nat.le_trans h total
  · intro q gate
    cases q with
    | inl p =>
      change gated p = true at gate
      change C * (((pairs ua ha).filter (fun a => pass p a.1)).length *
          ((pairs ua ha).filter (fun a => err p a.1)).length) ≤ e p * (ans.length * ans.length)
      simp only [ans, filterFst, pairSize]
      calc
        _ = (C * ((ua.filter (pass p)).length * (ua.filter (err p)).length)) *
            (ha.length * ha.length) := by ac_rfl
        _ ≤ (e p * (ua.length * ua.length)) * (ha.length * ha.length) :=
          Nat.mul_le_mul_right _ (work p gate)
        _ = _ := by ac_rfl
    | inr d => cases gate
  · intro q gate
    cases q with
    | inl p =>
      change gated p = false at gate
      change C * ((pairs ua ha).filter (fun a => err p a.1)).length ≤ e p * ans.length
      simp only [ans, filterFst, pairSize, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (plain p gate)
    | inr d =>
      change C * (ans.filter (fun _ => false)).length ≤ 0 * ans.length
      simp only [filterNone, Nat.mul_zero, Nat.zero_mul, Nat.le_refl]

/-- Conditional opening bound on a shared tape with distinct fresh-query limits.
The acceptance refinement is a premise on the ideal model's tapes. -/
theorem openingWithCounters [DecidableEq P] [DecidableEq D] [DecidableEq H]
    (ua : List A) (ha : List H) (nd : ha.Nodup)
    (gated : P → Bool) (pass err : P → A → Bool)
    (points : ∀ p, Dkt26Fold.PointBudget (ua.filter (pass p)).length
      (ua.filter (err p)).length ua.length (gated p))
    (mentionsP : P → List H) (mentionsD : D → List H)
    (μ ν : Nat) (capP : ∀ p, (mentionsP p).length ≤ ν) (capD : ∀ d, (mentionsD d).length ≤ μ)
    (s : Strat (Point P D) (A × H)) (n digests work challenges : Nat)
    (digestLimit : ∀ t ∈ seqs (pairs ua ha) n, digestCount (run s [] t) ≤ digests)
    (workLimit : ∀ t ∈ seqs (pairs ua ha) n, workCount (run s [] t) ≤ work)
    (challengeLimit : ∀ t ∈ seqs (pairs ua ha) n, challengeCount (run s [] t) ≤ challenges)
    (accepts : List (A × H) → Bool)
    (refinement : ∀ t, accepts t = true → (protocolError gated pass err (run s [] t) ||
      anyStep (digestStep mentionsP mentionsD) (run s [] t)) = true) :
    Dkt26Fold.fieldSize * ha.length * ((seqs (pairs ua ha) n).filter accepts).length ≤
      ((work + challenges) * ha.length + Dkt26Fold.fieldSize *
        digestBudget μ ν digests (work + challenges)) * (seqs (pairs ua ha) n).length := by
  have pc t (ht : t ∈ seqs (pairs ua ha) n) : protocolCount (run s [] t) ≤ work + challenges := by
    rw [protocolCount_eq]
    exact Nat.add_le_add (workLimit t ht) (challengeLimit t ht)
  have pw := protocolBoundByWeights ua ha gated pass err Dkt26Fold.fieldSize (fun _ => 1)
    (fun p h => by simpa [h] using (points p).bound)
    (fun p h => by simpa [h] using (points p).bound)
    s n (work + challenges) pc
  exact Dkt26Sound.combineOracleBounds (seqs (pairs ua ha) n) ha.length (work + challenges)
    _ accepts (fun t => protocolError gated pass err (run s [] t))
    (fun t => anyStep (digestStep mentionsP mentionsD) (run s [] t)) refinement pw
    (digestBound ua ha nd mentionsP mentionsD μ ν capP capD s n digests (work + challenges)
      digestLimit pc)

#print axioms digestBoundByTargets
#print axioms digestBound
#print axioms protocolBoundByWeights
#print axioms openingWithCounters

end Dkt26Oracle
