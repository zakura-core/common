/-
MerkleStable • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of MerkleOracle.olean, MerkleExtracts.olean>
lean -DwarningAsError=true MerkleStable.lean

What a clean memo holds under a named digest does not change afterwards.

`MerkleOracle.extraction` says that an opening accepted at the end is a
path of the memo as it was when the root was named. Here the same fact is
put as an equality of what is read off the memo at two moments, for trees
and for transcript chains, so that a point asked at one moment and a
statement made at the end read the same thing.

The memo is `ext ++ m0`, newest first, clean.

Trees. "The root is fixed" at the cut `m0` means: some point of `m0`
mentions `rt`. Then
* `extStable`      `Ext (ext ++ m0) rt idx r ↔ Ext m0 rt idx r`: the tree
                   under `rt` has the same leaf at every place;
* `definedStable`  `definedAt` is the same function at both moments;
* `halfStable`     so is `halfAt`.
The entry that first mentions the root need not be counted in `m0`: an
entry whose point is neither a leaf nor a node adds nothing to any tree
(`downTail`, `extTail`, `definedTail`, `halfTail`). So the word under
`rt` read off the memo just before the first point that names `rt` is
already the word read off at any later moment (`definedAsked`,
`halfAsked`).

Chains. A transcript state `d` reached from the start state `d0`:
* `reachMono`      a chain of the older memo is a chain of the newer;
* `reachOld`       if a point of `m0` mentions `d`, a chain to `d` in
                   `ext ++ m0` is a chain of `m0`;
* `reachTail`      an entry whose point is not a transcript step adds
                   nothing to any chain;
* `reachAsked`     so a chain to `d` at the end is a chain of the memo
                   just before the first point that names `d`;
* `reachEntry`     every item of a chain has its step in the memo.

Nothing here uses probability.
-/
import MerkleOracle
import MerkleExtracts

namespace MerkleOracle
open OracleRounds

section TreeStable
variable {A P R : Type} [DecidableEq A] (mentions : P → List A)
variable (leafP : R → P) (nodeP : A → A → P)

/-- The tree under a root that a point of the older memo mentions has the
same leaf at every place in the older memo and in the whole one. -/
theorem extStable (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p) (idx : List Bool) (r : R) :
    Ext leafP nodeP (ext ++ m0) rt idx r ↔ Ext leafP nodeP m0 rt idx r := by
  constructor
  · intro h
    obtain ⟨path,e,d⟩ := h
    exact ⟨path,e,downOld mentions leafP nodeP nodeMentions ext m0 clean path rt r rooted d⟩
  · intro h
    obtain ⟨path,e,d⟩ := h
    exact ⟨path,e,downMono leafP nodeP m0 (ext ++ m0)
      (fun x hx => List.mem_append.mpr (.inr hx)) path rt r d⟩

omit [DecidableEq A] in
/-- An entry whose point is neither a leaf nor a node is on no path. -/
theorem downTail (p : P) (a : A) (m : List (P × A))
    (notLeaf : ∀ r, leafP r ≠ p) (notNode : ∀ l r, nodeP l r ≠ p)
    (path : List (Bool × A)) (v : A) (r : R) (h : Down leafP nodeP ((p,a)::m) path v r) :
    Down leafP nodeP m path v r := by
  induction path generalizing v with
  | nil =>
    cases List.mem_cons.mp h with
    | inl e => exact absurd (Prod.mk.inj e).1 (notLeaf r)
    | inr t => exact t
  | cons x rest ih =>
    obtain ⟨b,s⟩ := x
    obtain ⟨c,hc,hr⟩ := h
    refine ⟨c,?_,ih c hr⟩
    cases List.mem_cons.mp hc with
    | inl e => exact absurd (Prod.mk.inj e).1 (notNode _ _)
    | inr t => exact t

omit [DecidableEq A] in
theorem extTail (p : P) (a : A) (m : List (P × A))
    (notLeaf : ∀ r, leafP r ≠ p) (notNode : ∀ l r, nodeP l r ≠ p)
    (rt : A) (idx : List Bool) (r : R) :
    Ext leafP nodeP ((p,a)::m) rt idx r ↔ Ext leafP nodeP m rt idx r := by
  constructor
  · intro h
    obtain ⟨path,e,d⟩ := h
    exact ⟨path,e,downTail leafP nodeP p a m notLeaf notNode path rt r d⟩
  · intro h
    obtain ⟨path,e,d⟩ := h
    exact ⟨path,e,downMono leafP nodeP m ((p,a)::m)
      (fun x hx => List.mem_cons.mpr (.inr hx)) path rt r d⟩
end TreeStable

section WordStable
open Lean.Grind
variable {K A P R : Type} [Field K] [DecidableEq A] {W : Nat}
variable (mentions : P → List A) (leafP : R → P) (nodeP : A → A → P)
variable (idx : K → List Bool)

omit [DecidableEq A] [Field K] in
/-- Two memos with the same leaf at every place under a root have the same
defined rows under it. -/
theorem definedCongr (m m' : List (P × A)) (rt : A)
    (same : ∀ ix row, Ext leafP nodeP m rt ix row ↔ Ext leafP nodeP m' rt ix row) :
    definedAt leafP nodeP idx m rt = definedAt leafP nodeP idx m' rt := by
  funext r
  unfold definedAt
  by_cases h : ∃ row, Ext leafP nodeP m rt (idx r) row
  · have h' : ∃ row, Ext leafP nodeP m' rt (idx r) row := by
      obtain ⟨row,x⟩ := h
      exact ⟨row,(same _ _).mp x⟩
    rw [@decide_eq_true _ (Classical.propDecidable _) h,
      @decide_eq_true _ (Classical.propDecidable _) h']
  · have h' : ¬ ∃ row, Ext leafP nodeP m' rt (idx r) row := by
      intro ⟨row,x⟩
      exact h ⟨row,(same _ _).mpr x⟩
    rw [@decide_eq_false _ (Classical.propDecidable _) h,
      @decide_eq_false _ (Classical.propDecidable _) h']

/-- And, both being clean, the same rows. -/
theorem halfCongr (half : R → Fin W → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (m m' : List (P × A)) (clean : Clean mentions m) (clean' : Clean mentions m') (rt : A)
    (same : ∀ ix row, Ext leafP nodeP m rt ix row ↔ Ext leafP nodeP m' rt ix row) :
    halfAt leafP nodeP idx half m rt = halfAt leafP nodeP idx half m' rt := by
  funext r
  by_cases h : ∃ row, Ext leafP nodeP m rt (idx r) row
  · obtain ⟨row,x⟩ := h
    rw [halfOf mentions leafP nodeP idx half leafInj nodeInj m clean rt r row x,
      halfOf mentions leafP nodeP idx half leafInj nodeInj m' clean' rt r row ((same _ _).mp x)]
  · have h' : ¬ ∃ row, Ext leafP nodeP m' rt (idx r) row := by
      intro ⟨row,x⟩
      exact h ⟨row,(same _ _).mpr x⟩
    unfold halfAt
    rw [@dif_neg _ (Classical.propDecidable _) h,@dif_neg _ (Classical.propDecidable _) h']

omit [Field K] in
/-- Stability of the defined rows: the memo is `ext ++ m0`, clean, and a
point of `m0` mentions the root. -/
theorem definedStable
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p) :
    definedAt leafP nodeP idx m0 rt = definedAt leafP nodeP idx (ext ++ m0) rt :=
  definedCongr leafP nodeP idx m0 (ext ++ m0) rt (fun ix row =>
    (extStable mentions leafP nodeP nodeMentions ext m0 clean rt rooted ix row).symm)

/-- Stability of the rows. -/
theorem halfStable (half : R → Fin W → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p) :
    halfAt leafP nodeP idx half m0 rt = halfAt leafP nodeP idx half (ext ++ m0) rt :=
  halfCongr mentions leafP nodeP idx half leafInj nodeInj m0 (ext ++ m0)
    (cleanSuffix mentions ext m0 clean) clean rt (fun ix row =>
      (extStable mentions leafP nodeP nodeMentions ext m0 clean rt rooted ix row).symm)

omit [Field K] in
/-- The defined rows under a root, read off the memo just before a point
that names the root and is not a point of a tree, are those read off at
any later moment. -/
theorem definedAsked
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (post pre : List (P × A)) (p : P) (a : A)
    (clean : Clean mentions (post ++ (p,a)::pre)) (rt : A) (names : rt ∈ mentions p)
    (notLeaf : ∀ r, leafP r ≠ p) (notNode : ∀ l r, nodeP l r ≠ p) :
    definedAt leafP nodeP idx pre rt = definedAt leafP nodeP idx (post ++ (p,a)::pre) rt := by
  have s1 : definedAt leafP nodeP idx pre rt = definedAt leafP nodeP idx ((p,a)::pre) rt :=
    definedCongr leafP nodeP idx pre ((p,a)::pre) rt (fun ix row =>
      (extTail leafP nodeP p a pre notLeaf notNode rt ix row).symm)
  rw [s1]
  exact definedStable mentions leafP nodeP idx nodeMentions post ((p,a)::pre) clean rt
    ⟨p,a,by simp,names⟩

/-- The same for the rows. -/
theorem halfAsked (half : R → Fin W → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (post pre : List (P × A)) (p : P) (a : A)
    (clean : Clean mentions (post ++ (p,a)::pre)) (rt : A) (names : rt ∈ mentions p)
    (notLeaf : ∀ r, leafP r ≠ p) (notNode : ∀ l r, nodeP l r ≠ p) :
    halfAt leafP nodeP idx half pre rt = halfAt leafP nodeP idx half (post ++ (p,a)::pre) rt := by
  have c1 : Clean mentions ((p,a)::pre) := cleanSuffix mentions post _ clean
  have c0 : Clean mentions pre := cleanTail mentions _ _ c1
  have s1 : halfAt leafP nodeP idx half pre rt = halfAt leafP nodeP idx half ((p,a)::pre) rt :=
    halfCongr mentions leafP nodeP idx half leafInj nodeInj pre ((p,a)::pre) c0 c1 rt
      (fun ix row => (extTail leafP nodeP p a pre notLeaf notNode rt ix row).symm)
  rw [s1]
  exact halfStable mentions leafP nodeP idx half leafInj nodeInj nodeMentions post ((p,a)::pre)
    clean rt ⟨p,a,by simp,names⟩
end WordStable

section ChainStable
variable {A P I : Type} [DecidableEq A] (mentions : P → List A) (absorbP : A → I → P)

omit [DecidableEq A] in
theorem reachMono (m m' : List (P × A)) (sub : ∀ x ∈ m, x ∈ m') (d0 : A)
    (items : List I) (d : A) (h : Reach absorbP m d0 items d) : Reach absorbP m' d0 items d := by
  induction items generalizing d with
  | nil => exact h
  | cons i prev ih =>
    obtain ⟨d',hd,hr⟩ := h
    exact ⟨d',sub _ hd,ih d' hr⟩

/-- A chain to a state that a point of the older memo mentions is a chain
of the older memo. -/
theorem reachOld (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (d0 : A)
    (items : List I) (d : A) (rooted : ∃ p a, (p,a) ∈ m0 ∧ d ∈ mentions p)
    (h : Reach absorbP (ext ++ m0) d0 items d) : Reach absorbP m0 d0 items d := by
  induction items generalizing d with
  | nil => exact h
  | cons i prev ih =>
    obtain ⟨p,a,hp,hv⟩ := rooted
    obtain ⟨d',hd,hr⟩ := h
    have old := cleanOlder mentions ext m0 clean p _ a d hp hv hd
    exact ⟨d',old,ih d' ⟨_,d,old,absorbMentions d' i⟩ hr⟩

omit [DecidableEq A] in
/-- An entry whose point is not a transcript step is on no chain. -/
theorem reachTail (p : P) (a : A) (m : List (P × A)) (notStep : ∀ d i, absorbP d i ≠ p)
    (d0 : A) (items : List I) (d : A) (h : Reach absorbP ((p,a)::m) d0 items d) :
    Reach absorbP m d0 items d := by
  induction items generalizing d with
  | nil => exact h
  | cons i prev ih =>
    obtain ⟨d',hd,hr⟩ := h
    refine ⟨d',?_,ih d' hr⟩
    cases List.mem_cons.mp hd with
    | inl e => exact absurd (Prod.mk.inj e).1 (notStep _ _)
    | inr t => exact t

/-- A chain to a state, at the end, is a chain of the memo just before a
point that names the state and is not a transcript step. -/
theorem reachAsked (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (post pre : List (P × A)) (p : P) (a : A)
    (clean : Clean mentions (post ++ (p,a)::pre)) (d0 : A) (items : List I) (d : A)
    (names : d ∈ mentions p) (notStep : ∀ d i, absorbP d i ≠ p)
    (h : Reach absorbP (post ++ (p,a)::pre) d0 items d) : Reach absorbP pre d0 items d :=
  reachTail absorbP p a pre notStep d0 items d
    (reachOld mentions absorbP absorbMentions post ((p,a)::pre) clean d0 items d
      ⟨p,a,by simp,names⟩ h)

omit [DecidableEq A] in
/-- Every item of a chain has its step in the memo. -/
theorem reachEntry (m : List (P × A)) (d0 : A) (items : List I) (d : A)
    (h : Reach absorbP m d0 items d) (i : I) (hi : i ∈ items) :
    ∃ d' d'', (absorbP d' i, d'') ∈ m := by
  induction items generalizing d with
  | nil => cases hi
  | cons j prev ih =>
    obtain ⟨d',hd,hr⟩ := h
    cases List.mem_cons.mp hi with
    | inl e => exact ⟨d',d,e ▸ hd⟩
    | inr t => exact ih d' hr t
end ChainStable

#print axioms extStable
#print axioms definedStable
#print axioms halfStable
#print axioms definedAsked
#print axioms halfAsked
#print axioms reachOld
#print axioms reachAsked
#print axioms reachEntry
end MerkleOracle
