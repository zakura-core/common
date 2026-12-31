/-
RootInstances • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of both levels' modules, FullHash, MerkleStable,
RootPoints> lean -DwarningAsError=true RootInstances.lean

Two ways to name a challenge point by what a transcript absorbed, each
with the property `RootPoints.Stable`, and `RootPoints.rootFull` for each.

1. `rootSound`: a point is any `n : N` with a first root `root1 n`, maybe
   a second root `root2 n`, and whatever else; it mentions its roots.
   The words are read off the memo under those roots (`rootReal`).
2. `chainSound`: a point is one digest, the state of the transcript. What
   was absorbed to reach that state is read off the memo (`itemsOf`),
   the roots are those among the absorbed items, in the order absorbed,
   and the words are read under the first two (`chainReal`).

In both, `interp` / `interpI` is any reading of a point of the opening
out of the committed words and what was absorbed. See `RootPoints.lean`
for the model, the win and what stays assumed.

Proved here
* `wordAtStable`  a word under a root that the older memo names is the
                  same at the end.
* `rootStable`    `Stable` for points named by their roots.
* `itemsSpec`, `itemsAsked`
                  the items read off the memo lead to the state, and the
                  list read just before a point that names the state is
                  the list read at the end (`reachUnique`, `reachAsked`).
* `chainStable`   `Stable` for points named by a transcript state.
* `rootSound`, `chainSound`
                  the bound `q * H * (accepting) ≤
                  (T * H + q * (T * (μ + (μ+1) * T))) * (tapes)`.
* `chainSound256` with 256-bit digests, `μ = 2` and `T ≤ 2^126`:
                  `2^127 * (accepting) ≤ T * (tapes)`.
-/
import RootPoints

namespace RootPoints
open Fold15 Adaptive AgreementLoss L2Sound L2MaskedSound

section Words
open Lean.Grind
variable {K A D R N : Type} [Field K] [DecidableEq A]
variable (mentions : D → List A) (ment : N → List A)
variable (leafP : R → D) (nodeP : A → A → D)

/-- The word under a root, if there is one: its defined rows and its
rows. With no root, the empty word. -/
noncomputable def wordAt (ix : K → List Bool) (e : R → Fin (2*(2*(2*(2*1)))) → K)
    (v : List (GPt N D × A)) (o : Option A) : (K → Bool) × (K → Fin (2*(2*(2*(2*1)))) → K) :=
  match o with
  | none => (fun _ => false,fun _ _ => 0)
  | some rt => (definedV leafP nodeP ix v rt,rowsV leafP nodeP e ix v rt)

/-- A word under a root that a point of the older memo mentions is the
same in the older memo and in the whole one. -/
theorem wordAtStable (ix : K → List Bool) (e : R → Fin (2*(2*(2*(2*1)))) → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (GPt N D × A)) (clean : MerkleOracle.Clean (gment mentions ment) (ext ++ m0))
    (o : Option A)
    (rooted : ∀ rt, o = some rt → ∃ p a, (p,a) ∈ m0 ∧ rt ∈ gment mentions ment p) :
    wordAt leafP nodeP ix e m0 o = wordAt leafP nodeP ix e (ext ++ m0) o := by
  cases o with
  | none => rfl
  | some rt =>
    have r := rooted rt rfl
    have d := MerkleOracle.definedStable (gment mentions ment) (leafG (N := N) leafP)
      (nodeG (N := N) nodeP) ix (fun l r => nodeMentions l r) ext m0 clean rt r
    have h := MerkleOracle.halfStable (gment mentions ment) (leafG (N := N) leafP)
      (nodeG (N := N) nodeP) ix e
      (fun r r' h => leafInj r r' (GPt.dig.inj h))
      (fun l r l' r' h => nodeInj l r l' r' (GPt.dig.inj h))
      (fun l r => nodeMentions l r) ext m0 clean rt r
    show (definedV leafP nodeP ix m0 rt,rowsV leafP nodeP e ix m0 rt) =
      (definedV leafP nodeP ix (ext ++ m0) rt,rowsV leafP nodeP e ix (ext ++ m0) rt)
    unfold definedV rowsV
    rw [d,h]

/-- A word under a root, read off the memo just before a challenge point
that names the root, is the word read off at any later moment. -/
theorem wordAtAsked (ix : K → List Bool) (e : R → Fin (2*(2*(2*(2*1)))) → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (post pre : List (GPt N D × A)) (n : N) (a : A)
    (clean : MerkleOracle.Clean (gment mentions ment) (post ++ (GPt.chal n,a)::pre))
    (o : Option A) (names : ∀ rt, o = some rt → rt ∈ ment n) :
    wordAt leafP nodeP ix e pre o = wordAt leafP nodeP ix e (post ++ (GPt.chal n,a)::pre) o := by
  cases o with
  | none => rfl
  | some rt =>
    have nm : rt ∈ gment mentions ment (GPt.chal n : GPt N D) := names rt rfl
    have d := MerkleOracle.definedAsked (gment mentions ment) (leafG (N := N) leafP)
      (nodeG (N := N) nodeP) ix (fun l r => nodeMentions l r) post pre (GPt.chal n) a clean rt nm
      (fun r h => by cases h) (fun l r h => by cases h)
    have h := MerkleOracle.halfAsked (gment mentions ment) (leafG (N := N) leafP)
      (nodeG (N := N) nodeP) ix e
      (fun r r' h => leafInj r r' (GPt.dig.inj h))
      (fun l r l' r' h => nodeInj l r l' r' (GPt.dig.inj h))
      (fun l r => nodeMentions l r) post pre (GPt.chal n) a clean rt nm
      (fun r h => by cases h) (fun l r h => by cases h)
    show (definedV leafP nodeP ix pre rt,rowsV leafP nodeP e ix pre rt) =
      (definedV leafP nodeP ix (post ++ (GPt.chal n,a)::pre) rt,
        rowsV leafP nodeP e ix (post ++ (GPt.chal n,a)::pre) rt)
    unfold definedV rowsV
    rw [d,h]
end Words

/-! ## Points named by their roots -/
section Roots
open Lean.Grind
variable {K A D R N : Type} [Field K] [DecidableEq A]
variable (mentions : D → List A) (leafP : R → D) (nodeP : A → A → D)
variable (ev ev2 : R → Fin (2*(2*(2*(2*1)))) → K) (idx idx2 : K → List Bool)
variable (root1 : N → A) (root2 : N → Option A)
variable (interp : (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → N → MAPt K)

/-- A point mentions its roots. -/
def rootMent (n : N) : List A := root1 n :: (root2 n).toList

/-- The point of the opening that `n` stands for: the first word read
under its first root, the second under its second root if it has one. -/
noncomputable def rootReal (v : List (GPt N D × A)) (n : N) : (K → Bool) × MAPt K :=
  ((wordAt leafP nodeP idx ev v (some (root1 n))).1,
    interp (wordAt leafP nodeP idx ev v (some (root1 n))).1
      (wordAt leafP nodeP idx ev v (some (root1 n))).2
      (wordAt leafP nodeP idx2 ev2 v (root2 n)).1
      (wordAt leafP nodeP idx2 ev2 v (root2 n)).2 n)

theorem rootStable
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r)) :
    Stable mentions (rootMent root1 root2)
      (rootReal leafP nodeP ev ev2 idx idx2 root1 root2 interp) := by
  intro post pre n a clean
  have w1 := wordAtAsked mentions (rootMent root1 root2) leafP nodeP idx ev leafInj nodeInj
    nodeMentions post pre n a clean (some (root1 n))
    (fun rt h => by
      cases h
      exact List.mem_cons_self)
  have w2 := wordAtAsked mentions (rootMent root1 root2) leafP nodeP idx2 ev2 leafInj nodeInj
    nodeMentions post pre n a clean (root2 n)
    (fun rt h => by
      unfold rootMent
      rw [h]
      simp)
  unfold rootReal
  rw [w1,w2]
end Roots

/-! ## Points named by the transcript's state -/
section Chain
open Lean.Grind
variable {K A D R I : Type} [Field K] [DecidableEq A]
variable (mentions : D → List A) (leafP : R → D) (nodeP : A → A → D)
variable (ev ev2 : R → Fin (2*(2*(2*(2*1)))) → K) (idx idx2 : K → List Bool)
variable (absorbP : A → I → D) (d0 : A) (itemRoots : I → List A)
variable (interpI : (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → Option (List I) → MAPt K)

/-- A transcript step as a point of the oracle. -/
def absorbG (d : A) (i : I) : GPt A D := .dig (absorbP d i)

/-- A point names one digest: the state of the transcript. -/
def chainMent (d : A) : List A := [d]

/-- What a memo of digests says was absorbed to reach the state `d` from
the start state, the last item first; `none` if no chain leads there. -/
noncomputable def itemsOf (v : List (GPt A D × A)) (d : A) : Option (List I) :=
  @dite _ (∃ items, MerkleOracle.Reach (absorbG absorbP) v d0 items d)
    (Classical.propDecidable _) (fun h => some (Classical.choose h)) (fun _ => none)

/-- The roots among the absorbed items, in the order absorbed. -/
def rootsOf (o : Option (List I)) : List A :=
  match o with
  | none => []
  | some items => items.reverse.flatMap itemRoots

/-- The point of the opening that the state `d` stands for: the items
absorbed to reach it, the first word read under the first root among
them and the second under the second. -/
noncomputable def chainReal (v : List (GPt A D × A)) (d : A) : (K → Bool) × MAPt K :=
  ((wordAt leafP nodeP idx ev v (rootsOf itemRoots (itemsOf absorbP d0 v d)).head?).1,
    interpI (wordAt leafP nodeP idx ev v (rootsOf itemRoots (itemsOf absorbP d0 v d)).head?).1
      (wordAt leafP nodeP idx ev v (rootsOf itemRoots (itemsOf absorbP d0 v d)).head?).2
      (wordAt leafP nodeP idx2 ev2 v (rootsOf itemRoots (itemsOf absorbP d0 v d)).tail.head?).1
      (wordAt leafP nodeP idx2 ev2 v (rootsOf itemRoots (itemsOf absorbP d0 v d)).tail.head?).2
      (itemsOf absorbP d0 v d))

omit [DecidableEq A] in
/-- The items read off a memo lead to the state. -/
theorem itemsSpec (v : List (GPt A D × A)) (d : A) (items : List I)
    (h : itemsOf absorbP d0 v d = some items) :
    MerkleOracle.Reach (absorbG absorbP) v d0 items d := by
  unfold itemsOf at h
  by_cases c : ∃ items, MerkleOracle.Reach (absorbG absorbP) v d0 items d
  · rw [@dif_pos _ (Classical.propDecidable _) c] at h
    cases h
    exact Classical.choose_spec c
  · rw [@dif_neg _ (Classical.propDecidable _) c] at h
    cases h

/-- In a clean memo, the items read just before a point that names the
state are the items read at the end: a chain to a named state neither
appears nor changes. -/
theorem itemsAsked
    (absorbInj : ∀ d i d' i', absorbP d i = absorbP d' i' → d = d' ∧ i = i')
    (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (post pre : List (GPt A D × A)) (d a : A)
    (clean : MerkleOracle.Clean (gment mentions chainMent) (post ++ (GPt.chal d,a)::pre)) :
    itemsOf absorbP d0 pre d = itemsOf absorbP d0 (post ++ (GPt.chal d,a)::pre) d := by
  unfold itemsOf
  by_cases h : ∃ items, MerkleOracle.Reach (absorbG absorbP) pre d0 items d
  · have up : ∀ items, MerkleOracle.Reach (absorbG absorbP) pre d0 items d →
        MerkleOracle.Reach (absorbG absorbP) (post ++ (GPt.chal d,a)::pre) d0 items d :=
      fun items r => MerkleOracle.reachMono (absorbG absorbP) pre _
        (fun x hx => List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hx)))) d0 items d r
    have hV : ∃ items,
        MerkleOracle.Reach (absorbG absorbP) (post ++ (GPt.chal d,a)::pre) d0 items d := by
      obtain ⟨items,r⟩ := h
      exact ⟨items,up items r⟩
    rw [@dif_pos _ (Classical.propDecidable _) h,@dif_pos _ (Classical.propDecidable _) hV]
    congr 1
    exact MerkleOracle.reachUnique (gment mentions chainMent) (absorbG absorbP)
      (fun d i d' i' e => absorbInj d i d' i' (GPt.dig.inj e))
      (fun d i => absorbMentions d i) _ clean d0 _ _ d
      (up _ (Classical.choose_spec h)) (Classical.choose_spec hV)
  · have hV : ¬ ∃ items,
        MerkleOracle.Reach (absorbG absorbP) (post ++ (GPt.chal d,a)::pre) d0 items d := by
      intro ⟨items,r⟩
      exact h ⟨items,MerkleOracle.reachAsked (gment mentions chainMent) (absorbG absorbP)
        (fun d i => absorbMentions d i) post pre (GPt.chal d) a clean d0 items d
        (List.mem_singleton.mpr rfl) (fun d i e => by cases e) r⟩
    rw [@dif_neg _ (Classical.propDecidable _) h,@dif_neg _ (Classical.propDecidable _) hV]

omit [DecidableEq A] in
/-- A root among the items read off a memo is mentioned by a transcript
step of that memo. -/
theorem rootNamed
    (rootMentions : ∀ d i rt, rt ∈ itemRoots i → rt ∈ mentions (absorbP d i))
    (v : List (GPt A D × A)) (d : A) (rt : A)
    (h : rt ∈ rootsOf itemRoots (itemsOf absorbP d0 v d)) :
    ∃ p a, (p,a) ∈ v ∧ rt ∈ gment mentions chainMent p := by
  cases e : itemsOf absorbP d0 v d with
  | none =>
    rw [e] at h
    cases h
  | some items =>
    rw [e] at h
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp h
    have reach := itemsSpec absorbP d0 v d items e
    obtain ⟨d',d'',hd⟩ := MerkleOracle.reachEntry (absorbG absorbP) v d0 items d reach i
      (List.mem_reverse.mp hi)
    exact ⟨_,d'',hd,rootMentions d' i rt hr⟩

theorem chainStable
    (absorbInj : ∀ d i d' i', absorbP d i = absorbP d' i' → d = d' ∧ i = i')
    (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (rootMentions : ∀ d i rt, rt ∈ itemRoots i → rt ∈ mentions (absorbP d i))
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r)) :
    Stable mentions chainMent
      (chainReal leafP nodeP ev ev2 idx idx2 absorbP d0 itemRoots interpI) := by
  intro post pre d a clean
  have eits := itemsAsked mentions absorbP d0 absorbInj absorbMentions post pre d a clean
  have eV : (post ++ [(GPt.chal d,a)]) ++ pre = post ++ (GPt.chal d,a)::pre := by simp
  have clean' : MerkleOracle.Clean (gment mentions chainMent)
      ((post ++ [((GPt.chal d : GPt A D),a)]) ++ pre) := by
    rw [eV]
    exact clean
  have w1 : wordAt leafP nodeP idx ev pre
        (rootsOf itemRoots (itemsOf absorbP d0 pre d)).head? =
      wordAt leafP nodeP idx ev (post ++ (GPt.chal d,a)::pre)
        (rootsOf itemRoots (itemsOf absorbP d0 pre d)).head? := by
    have x := wordAtStable mentions chainMent leafP nodeP idx ev leafInj nodeInj nodeMentions
      (post ++ [((GPt.chal d : GPt A D),a)]) pre clean'
      (rootsOf itemRoots (itemsOf absorbP d0 pre d)).head?
      (fun rt h => rootNamed mentions absorbP d0 itemRoots rootMentions pre d rt
        (List.mem_of_mem_head? (by rw [h]; rfl)))
    rw [eV] at x
    exact x
  have w2 : wordAt leafP nodeP idx2 ev2 pre
        (rootsOf itemRoots (itemsOf absorbP d0 pre d)).tail.head? =
      wordAt leafP nodeP idx2 ev2 (post ++ (GPt.chal d,a)::pre)
        (rootsOf itemRoots (itemsOf absorbP d0 pre d)).tail.head? := by
    have x := wordAtStable mentions chainMent leafP nodeP idx2 ev2 leafInj nodeInj nodeMentions
      (post ++ [((GPt.chal d : GPt A D),a)]) pre clean'
      (rootsOf itemRoots (itemsOf absorbP d0 pre d)).tail.head?
      (fun rt h => rootNamed mentions absorbP d0 itemRoots rootMentions pre d rt
        (List.mem_of_mem_tail (List.mem_of_mem_head? (by rw [h]; rfl))))
    rw [eV] at x
    exact x
  unfold chainReal
  rw [← eits,← w1,← w2]
end Chain

/-! ## The bound for each -/
section Sound
open Lean.Grind
variable {K U A D R N I : Type} [Field K] [IsCharP K 2] [DecidableEq K] [DecidableEq A]
variable (dom rs rs2 : List K) (work : List U) (pass1 pass2 passQ passS : U → Bool)
  (p1 p2 pq : U → Bool)
variable (ans : List A) (mentions : D → List A)
variable (leafP : R → D) (nodeP : A → A → D)
variable (ev ev2 : R → Fin (2*(2*(2*(2*1)))) → K) (idx idx2 : K → List Bool)
variable (code bind deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
variable (code2 e0 e1 e2 e3 : List K)
  (ms0 : List (Fin (2*(2*(2*399))) → K)) (ms1 : List (Fin (2*(2*399)) → K))
  (ms2 : List (Fin (2*399) → K)) (ms3 : List (Fin 399 → K))
variable (root1 : N → A) (root2 : N → Option A)
variable (interp : (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → N → MAPt K)
variable (absorbP : A → I → D) (d0 : A) (itemRoots : I → List A)
variable (interpI : (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → (K → Bool) → (K → Fin (2*(2*(2*(2*1)))) → K) → Option (List I) → MAPt K)

set_option linter.unusedSectionVars false in
open Classical in
/-- Challenge points named by their roots and what else the transcript
absorbed, nothing of the committed words. For any reading `interp` of a
point of the opening, and any strategy of at most `T` asks of either
kind, the tapes on which the verifier accepts an opening of a false
claim against the words its own hashes fix are at most
`T / 2^128 + T (μ + (μ+1) T) / H` of all tapes. A point names at most
two digests, so `2 ≤ μ`. -/
theorem rootSound [DecidableEq (GPt N D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nb : ∀ c ∈ bind, c ≠ 0) (depthb : bind.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nz2 : ∀ c ∈ code2, c ≠ 0) (depth2 : code2.length = 9)
    (l0 : e0.length = 12) (l1 : e1.length = 11) (l2 : e2.length = 10) (l3 : e3.length = 9)
    (q0 : ∀ c ∈ e0, c ≠ 0) (q1 : ∀ c ∈ e1, c ≠ 0) (q2 : ∀ c ∈ e2, c ≠ 0) (q3 : ∀ c ∈ e3, c ≠ 0)
    (u0 : ms0.Nodup) (f0 : ∀ u, u ∈ ms0) (u1 : ms1.Nodup) (f1 : ∀ u, u ∈ ms1)
    (u2 : ms2.Nodup) (f2 : ∀ u, u ∈ ms2) (u3 : ms3.Nodup) (f3 : ∀ u, u ∈ ms3)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (two : 2 ≤ μ)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (s : OracleRounds.Strat (GPt N D) (FullHash.HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length *
      ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter (fun t =>
        decide (GWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions (rootMent root1 root2)
          (rootReal leafP nodeP ev ev2 idx idx2 root1 root2 interp) leafP nodeP ev
          ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0
          e1 e2 e3 ms0 ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) *
        (OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).length :=
  rootFull dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions (rootMent root1 root2)
    (rootReal leafP nodeP ev ev2 idx idx2 root1 root2 interp)
      leafP nodeP ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
      msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
    (rootStable mentions leafP nodeP ev ev2 idx idx2 root1 root2 interp leafInj nodeInj
      nodeMentions)
      nd sz all word gate1 gate2 gateQ gateS g1 g2 gq nc depth nb depthb len0 len1 len2 len3
      np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2
      depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2 ansNd μ cap
    (fun n => by
      unfold rootMent
      cases root2 n with
      | none =>
        show 1 ≤ μ
        omega
      | some r => exact two)
    leafInj nodeInj nodeMentions s T within m

set_option linter.unusedSectionVars false in
open Classical in
/-- Challenge points named by the state of the transcript alone. What
was absorbed, the roots among it and the words under them are read off
the memo. Same bound. -/
theorem chainSound [DecidableEq (GPt A D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nb : ∀ c ∈ bind, c ≠ 0) (depthb : bind.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nz2 : ∀ c ∈ code2, c ≠ 0) (depth2 : code2.length = 9)
    (l0 : e0.length = 12) (l1 : e1.length = 11) (l2 : e2.length = 10) (l3 : e3.length = 9)
    (q0 : ∀ c ∈ e0, c ≠ 0) (q1 : ∀ c ∈ e1, c ≠ 0) (q2 : ∀ c ∈ e2, c ≠ 0) (q3 : ∀ c ∈ e3, c ≠ 0)
    (u0 : ms0.Nodup) (f0 : ∀ u, u ∈ ms0) (u1 : ms1.Nodup) (f1 : ∀ u, u ∈ ms1)
    (u2 : ms2.Nodup) (f2 : ∀ u, u ∈ ms2) (u3 : ms3.Nodup) (f3 : ∀ u, u ∈ ms3)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (one : 1 ≤ μ)
    (absorbInj : ∀ d i d' i', absorbP d i = absorbP d' i' → d = d' ∧ i = i')
    (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (rootMentions : ∀ d i rt, rt ∈ itemRoots i → rt ∈ mentions (absorbP d i))
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (s : OracleRounds.Strat (GPt A D) (FullHash.HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (m : Nat) :
    q * ans.length *
      ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter (fun t =>
        decide (GWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions chainMent
          (chainReal leafP nodeP ev ev2 idx idx2 absorbP d0 itemRoots interpI) leafP nodeP ev
          ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0
          e1 e2 e3 ms0 ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      (T * ans.length + q * (T * (μ + (μ+1) * T))) *
        (OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).length :=
  rootFull dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions chainMent
    (chainReal leafP nodeP ev ev2 idx idx2 absorbP d0 itemRoots interpI)
      leafP nodeP ev ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2
      msgs3 code2 e0 e1 e2 e3 ms0 ms1 ms2 ms3
    (chainStable mentions leafP nodeP ev ev2 idx idx2 absorbP d0 itemRoots interpI absorbInj
      absorbMentions rootMentions leafInj nodeInj nodeMentions)
      nd sz all word gate1 gate2 gateQ gateS g1 g2 gq nc depth nb depthb len0 len1 len2 len3
      np0 np1 np2 np3 uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2
      depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1 u2 f2 u3 f3 nr2 dr2 ansNd μ cap
    (fun _ => one)
    leafInj nodeInj nodeMentions s T within m

/-- The bound with 256-bit digests, at most two digests written in a
point, and at most 2^126 asks. -/
theorem to127 (H W N T μ : Nat) (digests : H = 2^256) (mu : μ = 2) (few : T ≤ 2^126)
    (main : q * H * W ≤ (T * H + q * (T * (μ + (μ+1) * T))) * N) : 2^127 * W ≤ T * N := by
  subst digests
  subst mu
  have a : 2 + (2+1) * T ≤ 2^128 := by
    have t3 : (2+1) * T ≤ (2+1) * 2^126 := Nat.mul_le_mul_left _ few
    exact Nat.le_trans (Nat.add_le_add_left t3 2) (by decide)
  have k1 : q * (T * (2 + (2+1) * T)) ≤ T * 2^256 := by
    have b : q * (T * (2 + (2+1) * T)) ≤ q * (T * 2^128) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
    have e : q * (T * 2^128) = T * 2^256 := by
      show 2^128 * (T * 2^128) = T * 2^256
      rw [show (2:Nat)^256 = 2^128 * 2^128 by decide]
      ac_rfl
    rw [e] at b
    exact b
  have k2 : q * 2^256 * W ≤ (T * 2^256 + T * 2^256) * N :=
    Nat.le_trans main (Nat.mul_le_mul_right _ (Nat.add_le_add_left k1 _))
  have e1 : q * 2^256 * W = 2^256 * (2 * (2^127 * W)) := by
    show 2^128 * 2^256 * W = _
    rw [show (2:Nat)^128 = 2 * 2^127 by decide]
    ac_rfl
  have e2 : (T * 2^256 + T * 2^256) * N = 2^256 * (2 * (T * N)) := by
    rw [← Nat.two_mul]
    ac_rfl
  rw [e1,e2] at k2
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left k2 (by decide)) (by decide)

set_option linter.unusedSectionVars false in
open Classical in
/-- The summary. Challenge points are named by the state of the
transcript; digests have 256 bits; a hashed point writes at most two
digests; the adversary asks at most 2^126 times, challenges and hashes
together. Then `2^127` times the tapes on which the verifier accepts an
opening of a false claim is at most `T` times all tapes. -/
theorem chainSound256 [DecidableEq (GPt A D)]
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (gateQ : (work.filter passQ).length ≤ 2^46) (gateS : (work.filter passS).length ≤ 2^55)
    (g1 : (work.filter p1).length ≤ 2^47) (g2 : (work.filter p2).length ≤ 2^55)
    (gq : (work.filter pq).length ≤ 2^46)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nb : ∀ c ∈ bind, c ≠ 0) (depthb : bind.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (nz2 : ∀ c ∈ code2, c ≠ 0) (depth2 : code2.length = 9)
    (l0 : e0.length = 12) (l1 : e1.length = 11) (l2 : e2.length = 10) (l3 : e3.length = 9)
    (q0 : ∀ c ∈ e0, c ≠ 0) (q1 : ∀ c ∈ e1, c ≠ 0) (q2 : ∀ c ∈ e2, c ≠ 0) (q3 : ∀ c ∈ e3, c ≠ 0)
    (u0 : ms0.Nodup) (f0 : ∀ u, u ∈ ms0) (u1 : ms1.Nodup) (f1 : ∀ u, u ∈ ms1)
    (u2 : ms2.Nodup) (f2 : ∀ u, u ∈ ms2) (u3 : ms3.Nodup) (f3 : ∀ u, u ∈ ms3)
    (nr2 : rs2.length = AgreementLoss2.n) (dr2 : rs2.Nodup)
    (ansNd : ans.Nodup) (μ : Nat) (cap : ∀ d, (mentions d).length ≤ μ)
    (mu : μ = 2) (digests : ans.length = 2^256)
    (absorbInj : ∀ d i d' i', absorbP d i = absorbP d' i' → d = d' ∧ i = i')
    (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (rootMentions : ∀ d i rt, rt ∈ itemRoots i → rt ∈ mentions (absorbP d i))
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (s : OracleRounds.Strat (GPt A D) (FullHash.HSym U K A)) (T : Nat)
    (within : OracleRounds.Within s T) (few : T ≤ 2^126) (m : Nat) :
    2^127 *
      ((OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).filter (fun t =>
        decide (GWin rs rs2 pass1 pass2 passQ passS p1 p2 pq mentions chainMent
          (chainReal leafP nodeP ev ev2 idx idx2 absorbP d0 itemRoots interpI) leafP nodeP ev
          ev2 idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0
          e1 e2 e3 ms0 ms1 ms2 ms3 (OracleRounds.run s [] t)))).length ≤
      T * (OracleRounds.seqs (FullHash.hanswers dom rs rs2 work ans) m).length :=
  to127 _ _ _ T μ digests mu few
    (chainSound dom rs rs2 work pass1 pass2 passQ passS p1 p2 pq ans mentions leafP nodeP ev ev2
      idx idx2 code bind deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3 code2 e0 e1 e2
      e3 ms0 ms1 ms2 ms3 absorbP d0 itemRoots interpI nd sz all word gate1 gate2 gateQ gateS g1
      g2 gq nc depth nb depthb len0 len1 len2 len3 np0 np1 np2 np3 uniq16 full16 uniq0 full0
      uniq1 full1 uniq2 full2 uniq3 full3 nr dr nz2 depth2 l0 l1 l2 l3 q0 q1 q2 q3 u0 f0 u1 f1
      u2 f2 u3 f3 nr2 dr2 ansNd μ cap (by omega) absorbInj absorbMentions rootMentions leafInj
      nodeInj nodeMentions s T within m)

#print axioms rootStable
#print axioms itemsAsked
#print axioms chainStable
#print axioms rootSound
#print axioms chainSound
#print axioms chainSound256
end Sound
end RootPoints
