import Dkt26Oracle

/-!
Register attempt data from the memo at the first queried side of a point.
The other side uses the same data. Registration preserves the raw run's
answers, cache behavior, and fresh-query counts on every tape.
-/

namespace Dkt26Register

open OracleRounds Dkt26Oracle

variable {P D L A H : Type}

def forgetPoint : Point (P × L) D → Point P D
  | (.inl (p, _), side) => (.inl p, side)
  | (.inr d, side) => (.inr d, side)

def forgetMemo (m : Memo (P × L) D A H) : Memo P D A H :=
  m.map fun (q, a) => (forgetPoint q, a)

def labelAt [DecidableEq P] : Memo (P × L) D A H → P → Option L
  | [], _ => none
  | (((.inl (p, l), _), _) :: m), q => if p = q then some l else labelAt m q
  | (((.inr _, _), _) :: m), q => labelAt m q

def LabelsAgree [DecidableEq P] (m : Memo (P × L) D A H) : Prop :=
  ∀ p l side a, ((.inl (p, l), side), a) ∈ m → labelAt m p = some l

/-- A registered label was chosen before a query for that attempt. -/
def LabelsFromFirst [DecidableEq P] (choose : Memo P D A H → P → L)
    (m : Memo (P × L) D A H) : Prop :=
  ∀ p l, labelAt m p = some l →
    ∃ post pre side a, m = post ++ ((.inl (p, l), side), a) :: pre ∧
      labelAt pre p = none ∧ choose (forgetMemo pre) p = l

def register [DecidableEq P] (choose : Memo P D A H → P → L) (m : Memo (P × L) D A H) :
    Point P D → Point (P × L) D
  | (.inl p, side) => (.inl (p, (labelAt m p).getD (choose (forgetMemo m) p)), side)
  | (.inr d, side) => (.inr d, side)

theorem forgetRegister [DecidableEq P] (choose : Memo P D A H → P → L)
    (m : Memo (P × L) D A H) (q : Point P D) : forgetPoint (register choose m q) = q := by
  obtain ⟨p, side⟩ := q
  cases p <;> rfl

private theorem registerExisting [DecidableEq P] (choose : Memo P D A H → P → L)
    (m : Memo (P × L) D A H) (agree : LabelsAgree m)
    (q : Point (P × L) D) (a : A × H) (present : (q, a) ∈ m) :
    register choose m (forgetPoint q) = q := by
  obtain ⟨point, side⟩ := q
  cases point with
  | inr d => rfl
  | inl key =>
    obtain ⟨p, l⟩ := key
    simp only [forgetPoint, register, agree p l side a present, Option.getD_some]

private theorem labelsAgreeCons [DecidableEq P] (choose : Memo P D A H → P → L)
    (m : Memo (P × L) D A H) (agree : LabelsAgree m) (q : Point P D) (a : A × H) :
    LabelsAgree ((register choose m q, a) :: m) := by
  obtain ⟨key, side⟩ := q
  cases key with
  | inr d =>
    intro p l s v present
    rcases List.mem_cons.mp present with head | tail
    · cases head
    · exact agree p l s v tail
  | inl p =>
    let l := (labelAt m p).getD (choose (forgetMemo m) p)
    change LabelsAgree (((.inl (p, l), side), a) :: m)
    intro key label s v present
    rcases List.mem_cons.mp present with head | tail
    · cases head
      simp [labelAt]
    · have known := agree key label s v tail
      by_cases same : p = key
      · simp [labelAt, l, same, known]
      · simpa only [labelAt, if_neg same] using known

private theorem labelsFromFirstCons [DecidableEq P] (choose : Memo P D A H → P → L)
    (m : Memo (P × L) D A H) (origins : LabelsFromFirst choose m)
    (q : Point P D) (a : A × H) :
    LabelsFromFirst choose ((register choose m q, a) :: m) := by
  intro p l registeredLabel
  have lift (old : labelAt m p = some l) :
      ∃ post pre side reply, (register choose m q, a) :: m =
        post ++ ((.inl (p, l), side), reply) :: pre ∧
        labelAt pre p = none ∧ choose (forgetMemo pre) p = l := by
    obtain ⟨post, pre, side, reply, split, first, label⟩ := origins p l old
    exact ⟨(register choose m q, a) :: post, pre, side, reply, congrArg _ split, first, label⟩
  obtain ⟨key, side⟩ := q
  cases key with
  | inr d => exact lift registeredLabel
  | inl k =>
    by_cases eq : k = p
    · subst k
      simp [register, labelAt] at registeredLabel
      cases known : labelAt m p with
      | some label =>
        rw [known, Option.getD_some] at registeredLabel
        exact lift (known.trans (congrArg some registeredLabel))
      | none =>
        rw [known, Option.getD_none] at registeredLabel
        refine ⟨[], m, side, a, ?_, known, registeredLabel⟩
        simp [register, known, registeredLabel]
    · exact lift (by simpa only [register, labelAt, if_neg eq] using registeredLabel)

private theorem lookMap [DecidableEq P] [DecidableEq L]
    (f : L → P) (m : List (L × A)) (p : P) (q : L)
    (same : ∀ e ∈ m, (e.1 = q) ↔ (f e.1 = p)) :
    look m q = look (m.map fun e => (f e.1, e.2)) p := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    have head := same e List.mem_cons_self
    have tail := ih (fun e h => same e (List.mem_cons_of_mem _ h))
    simp only [look, List.map_cons, head, tail]

theorem lookRegister [DecidableEq P] [DecidableEq D] [DecidableEq L]
    (choose : Memo P D A H → P → L) (m : Memo (P × L) D A H) (agree : LabelsAgree m)
    (q : Point P D) : look m (register choose m q) = look (forgetMemo m) q := by
  refine lookMap forgetPoint m q (register choose m q) (fun e he => ⟨?_, ?_⟩)
  · intro eq
    rw [eq, forgetRegister]
  · intro eq
    rw [← eq, registerExisting choose m agree e.1 e.2 he]

/-- Annotation is chosen from the history before the first side is drawn.
The strategy then uses the oracle memo itself to retain the annotation. -/
def registered [DecidableEq P] [DecidableEq D] [DecidableEq L]
    (choose : Memo P D A H → P → L) :
    Strat (Point P D) (A × H) → Memo (P × L) D A H → Strat (Point (P × L) D) (A × H)
  | .done, _ => .done
  | .ask q next, m =>
    let r := register choose m q
    .ask r fun a => registered choose (next a)
      (if (look m r).isSome then m else (r, a) :: m)

theorem runRegistered [DecidableEq P] [DecidableEq D] [DecidableEq L]
    (choose : Memo P D A H → P → L) (s : Strat (Point P D) (A × H))
    (m : Memo (P × L) D A H) (agree : LabelsAgree m) (origins : LabelsFromFirst choose m)
    (tape : List (A × H)) :
    let result := run (registered choose s m) m tape
    forgetMemo result = run s (forgetMemo m) tape ∧
      LabelsAgree result ∧ LabelsFromFirst choose result := by
  induction s generalizing m tape with
  | done => exact ⟨rfl, agree, origins⟩
  | ask q next ih =>
    change _ ∧ _
    unfold registered
    let r := register choose m q
    let k := fun a => registered choose (next a) (if (look m r).isSome then m else (r, a) :: m)
    show forgetMemo (run (.ask r k) m tape) = run (.ask q next) (forgetMemo m) tape ∧
      LabelsAgree (run (.ask r k) m tape) ∧ LabelsFromFirst choose (run (.ask r k) m tape)
    have same := lookRegister choose m agree q
    change look m r = look (forgetMemo m) q at same
    cases hit : look m r with
    | some a =>
      rw [runSome r k m tape a hit, runSome q next (forgetMemo m) tape a (same ▸ hit)]
      simpa only [k, hit, Option.isSome_some, if_true] using ih a m agree origins tape
    | none =>
      cases tape with
      | nil =>
        rw [runNil r k m hit, runNil q next (forgetMemo m) (same ▸ hit)]
        exact ⟨rfl, agree, origins⟩
      | cons a rest =>
        rw [runCons r k m a rest hit, runCons q next (forgetMemo m) a rest (same ▸ hit)]
        have extended := ih a ((r, a) :: m) (labelsAgreeCons choose m agree q a)
          (labelsFromFirstCons choose m origins q a) rest
        have erased : forgetMemo ((r, a) :: m) = (q, a) :: forgetMemo m := by
          simp only [forgetMemo, List.map_cons, r, forgetRegister]
        rw [erased] at extended
        simpa only [k, hit, Option.isSome_none, if_false] using extended

theorem runRegisteredEmpty [DecidableEq P] [DecidableEq D] [DecidableEq L]
    (choose : Memo P D A H → P → L) (s : Strat (Point P D) (A × H))
    (tape : List (A × H)) :
    let result := run (registered choose s []) [] tape
    forgetMemo result = run s [] tape ∧ LabelsAgree result ∧ LabelsFromFirst choose result :=
  runRegistered choose s [] (by simp [LabelsAgree]) (by simp [LabelsFromFirst, labelAt]) tape

/-- Fresh counts are properties of the kind and side, so they survive erasure. -/
theorem forgetCounts (m : Memo (P × L) D A H) :
    digestCount (forgetMemo m) = digestCount m ∧
      workCount (forgetMemo m) = workCount m ∧
      challengeCount (forgetMemo m) = challengeCount m := by
  induction m with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e m ih =>
    obtain ⟨⟨p, side⟩, a⟩ := e
    cases p <;> cases side <;>
      simpa [forgetMemo, forgetPoint, digestCount, workCount, challengeCount, sumCons] using ih

private theorem forgetHistory (mentionsP : P → List H) (mentionsD : D → List H)
    (m : Memo (P × L) D A H) :
    history (fun p => mentionsP p.1) mentionsD m = history mentionsP mentionsD (forgetMemo m) := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨⟨p, side⟩, a⟩ := e
    cases p <;> simpa only [history, forgetMemo, List.map_cons, List.flatMap_cons, forgetPoint] using
      congrArg (fun x => _ ++ x) ih

theorem forgetDigestError [DecidableEq H] (mentionsP : P → List H) (mentionsD : D → List H)
    (m : Memo (P × L) D A H) :
    MerkleOracle.anyStep (digestStep (fun p => mentionsP p.1) mentionsD) m =
      MerkleOracle.anyStep (digestStep mentionsP mentionsD) (forgetMemo m) := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨⟨p, side⟩, a⟩ := e
    cases p <;> simp only [forgetMemo, List.map_cons, forgetPoint, MerkleOracle.anyStep,
      digestStep, ih, forgetHistory mentionsP mentionsD m]

def HistoryStable [DecidableEq H] (choose : Memo P D A H → P → L)
    (mentionsP : P → List H) (mentionsD : D → List H) : Prop :=
  ∀ (post pre : Memo P D A H) p side a,
    let m := post ++ ((.inl p, side), a) :: pre
    MerkleOracle.anyStep (digestStep mentionsP mentionsD) m = false →
      choose pre p = choose m p

/-- If data is stable from a naming cut onwards, a registered label can be
read from the final clean raw memo. -/
theorem labelAtEnd [DecidableEq P] [DecidableEq H] (choose : Memo P D A H → P → L)
    (mentionsP : P → List H) (mentionsD : D → List H)
    (stable : HistoryStable choose mentionsP mentionsD)
    (m : Memo (P × L) D A H) (origins : LabelsFromFirst choose m)
    (clean : MerkleOracle.anyStep (digestStep mentionsP mentionsD) (forgetMemo m) = false)
    {p : P} {l : L} (registeredLabel : labelAt m p = some l) :
    l = choose (forgetMemo m) p := by
  obtain ⟨post, pre, side, a, split, _, eq⟩ := origins p l registeredLabel
  have erased : forgetMemo m = forgetMemo post ++ ((.inl p, side), a) :: forgetMemo pre := by
    rw [split]
    simp only [forgetMemo, List.map_append, List.map_cons, forgetPoint]
  rw [erased] at clean ⊢
  exact eq.symm.trans (stable (forgetMemo post) (forgetMemo pre) p side a clean)

/-- Read an attempt's data from the final raw history when testing its replies. -/
def finalProtocolError [DecidableEq P] [DecidableEq D]
    (choose : Memo P D A H → P → L) (gated : P × L → Bool) (pass err : (P × L) → A → Bool)
    (m : Memo P D A H) : Bool :=
  protocolError (fun p => gated (p, choose m p)) (fun p => pass (p, choose m p))
    (fun p => err (p, choose m p)) m

theorem protocolErrorAtEnd [DecidableEq P] [DecidableEq D] [DecidableEq L] [DecidableEq H]
    (choose : Memo P D A H → P → L) (mentionsP : P → List H) (mentionsD : D → List H)
    (stable : HistoryStable choose mentionsP mentionsD)
    (gated : P × L → Bool) (pass err : (P × L) → A → Bool) (m : Memo (P × L) D A H)
    (agree : LabelsAgree m) (origins : LabelsFromFirst choose m)
    (clean : MerkleOracle.anyStep (digestStep mentionsP mentionsD) (forgetMemo m) = false) :
    protocolError gated pass err m = finalProtocolError choose gated pass err (forgetMemo m) := by
  have same p l side a (present : ((.inl (p, l), side), a) ∈ m) :
      protocolErrorAt gated pass err m (p, l) =
        protocolErrorAt (fun p => gated (p, choose (forgetMemo m) p))
          (fun p => pass (p, choose (forgetMemo m) p))
          (fun p => err (p, choose (forgetMemo m) p)) (forgetMemo m) p := by
    have known := agree p l side a present
    have label := labelAtEnd choose mentionsP mentionsD stable m origins clean known
    have both (b : Bool) : look m (.inl (p, l), b) = look (forgetMemo m) (.inl p, b) := by
      simpa only [register, known, Option.getD_some] using
        lookRegister choose m agree (.inl p, b)
    rw [protocolErrorAt_eq, protocolErrorAt_eq, both false, both true, ← label]
  apply Bool.eq_iff_iff.mpr
  simp only [finalProtocolError, protocolError_iff]
  constructor
  · rintro ⟨⟨p, l⟩, side, a, present, error⟩
    refine ⟨p, side, a, List.mem_map.mpr ⟨_, present, rfl⟩, ?_⟩
    rwa [← same p l side a present]
  · rintro ⟨p, side, a, present, error⟩
    obtain ⟨⟨⟨key, b⟩, reply⟩, seen, eq⟩ := List.mem_map.mp present
    cases key with
    | inr d => cases eq
    | inl k =>
      obtain ⟨q, l⟩ := k
      have id := Sum.inl.inj (Prod.mk.inj (Prod.mk.inj eq).1).1
      subst q
      exact ⟨(p, l), b, reply, seen, (same p l b reply seen).trans error⟩

/-- The split opening bound permits data selected at the first side of each
attempt. Its counters refer to the original unannotated strategy. -/
theorem openingWithRegistration [DecidableEq P] [DecidableEq D] [DecidableEq L] [DecidableEq H]
    (ua : List A) (ha : List H) (nd : ha.Nodup)
    (gated : P × L → Bool) (pass err : (P × L) → A → Bool)
    (points : ∀ p, Dkt26Fold.PointBudget (ua.filter (pass p)).length
      (ua.filter (err p)).length ua.length (gated p))
    (mentionsP : P → List H) (mentionsD : D → List H)
    (μ ν : Nat) (capP : ∀ p, (mentionsP p).length ≤ ν) (capD : ∀ d, (mentionsD d).length ≤ μ)
    (choose : Memo P D A H → P → L) (s : Strat (Point P D) (A × H))
    (n digests work challenges : Nat)
    (digestLimit : ∀ t ∈ seqs (pairs ua ha) n, digestCount (run s [] t) ≤ digests)
    (workLimit : ∀ t ∈ seqs (pairs ua ha) n, workCount (run s [] t) ≤ work)
    (challengeLimit : ∀ t ∈ seqs (pairs ua ha) n, challengeCount (run s [] t) ≤ challenges)
    (accepts : List (A × H) → Bool)
    (refinement : ∀ t, accepts t = true →
      let m := run (registered choose s []) [] t
      (protocolError gated pass err m ||
        MerkleOracle.anyStep (digestStep (fun p => mentionsP p.1) mentionsD) m) = true) :
    Dkt26Fold.fieldSize * ha.length * ((seqs (pairs ua ha) n).filter accepts).length ≤
      ((work + challenges) * ha.length + Dkt26Fold.fieldSize *
        digestBudget μ ν digests (work + challenges)) * (seqs (pairs ua ha) n).length := by
  let u := registered choose s []
  have counts t :
      digestCount (run s [] t) = digestCount (run u [] t) ∧
        workCount (run s [] t) = workCount (run u [] t) ∧
        challengeCount (run s [] t) = challengeCount (run u [] t) := by
    have h := forgetCounts (run u [] t)
    have erased := (runRegisteredEmpty choose s t).1
    change forgetMemo (run u [] t) = run s [] t at erased
    rwa [erased] at h
  exact openingWithCounters ua ha nd gated pass err points (fun p => mentionsP p.1) mentionsD
    μ ν (fun p => capP p.1) capD u n digests work challenges
    (fun t ht => (counts t).1 ▸ digestLimit t ht)
    (fun t ht => (counts t).2.1 ▸ workLimit t ht)
    (fun t ht => (counts t).2.2 ▸ challengeLimit t ht)
    accepts refinement

/-- Compose the split proof using only error events on the raw history.
Stable commitment data can be read at the end while the oracle proof uses
the data registered before the first side at each attempt. -/
theorem openingWithStableData [DecidableEq P] [DecidableEq D] [DecidableEq L] [DecidableEq H]
    (ua : List A) (ha : List H) (nd : ha.Nodup)
    (gated : P × L → Bool) (pass err : (P × L) → A → Bool)
    (points : ∀ p, Dkt26Fold.PointBudget (ua.filter (pass p)).length
      (ua.filter (err p)).length ua.length (gated p))
    (mentionsP : P → List H) (mentionsD : D → List H)
    (μ ν : Nat) (capP : ∀ p, (mentionsP p).length ≤ ν) (capD : ∀ d, (mentionsD d).length ≤ μ)
    (choose : Memo P D A H → P → L) (stable : HistoryStable choose mentionsP mentionsD)
    (s : Strat (Point P D) (A × H)) (n digests work challenges : Nat)
    (digestLimit : ∀ t ∈ seqs (pairs ua ha) n, digestCount (run s [] t) ≤ digests)
    (workLimit : ∀ t ∈ seqs (pairs ua ha) n, workCount (run s [] t) ≤ work)
    (challengeLimit : ∀ t ∈ seqs (pairs ua ha) n, challengeCount (run s [] t) ≤ challenges)
    (accepts : List (A × H) → Bool)
    (refinement : ∀ t, accepts t = true →
      let m := run s [] t
      (finalProtocolError choose gated pass err m ||
        MerkleOracle.anyStep (digestStep mentionsP mentionsD) m) = true) :
    Dkt26Fold.fieldSize * ha.length * ((seqs (pairs ua ha) n).filter accepts).length ≤
      ((work + challenges) * ha.length + Dkt26Fold.fieldSize *
        digestBudget μ ν digests (work + challenges)) * (seqs (pairs ua ha) n).length := by
  refine openingWithRegistration ua ha nd gated pass err points mentionsP mentionsD μ ν capP capD
    choose s n digests work challenges digestLimit workLimit challengeLimit accepts ?_
  intro t ht
  let m := run (registered choose s []) [] t
  have ⟨erased, agree, origins⟩ := runRegisteredEmpty choose s t
  change forgetMemo m = run s [] t at erased
  change (protocolError gated pass err m ||
    MerkleOracle.anyStep (digestStep (fun p => mentionsP p.1) mentionsD) m) = true
  have outcome := refinement t ht
  dsimp only at outcome
  rw [← erased] at outcome
  rw [forgetDigestError]
  cases clean : MerkleOracle.anyStep (digestStep mentionsP mentionsD) (forgetMemo m) with
  | true => simp only [Bool.or_true]
  | false =>
    rw [protocolErrorAtEnd choose mentionsP mentionsD stable gated pass err m agree origins clean]
    rw [clean] at outcome
    exact outcome

#print axioms runRegistered
#print axioms forgetCounts
#print axioms labelAtEnd
#print axioms openingWithRegistration
#print axioms openingWithStableData

end Dkt26Register
