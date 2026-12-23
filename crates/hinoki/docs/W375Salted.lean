/-
  Ideal salted leaves for two commitments, Lean 4.36, after W375Joint.
  Fix the first rows and a rule for the second rows before sampling a
  shared domain-separated random function, salts and labels. Give the
  observer even the entire vector of leaf hashes.
  A public root and sibling paths can be computed
  from those labels. The observer can open rows and query the leaf oracle
  adaptively, including after a reveal. Transcript processing is arbitrary.

  The ideal observer has independent labels and a fresh oracle table.
  The simulator installs a label at its salted row only upon disclosure.
  It only requests the rows that the observer opens. Neither experiment
  tests the proof's good event. Queries are classical and individually
  addressed. This model does not replace the keyed salt stream in Rust,
  handle quantum queries or identify the concrete digest with a random
  function. The second commitment may depend on all first labels, before reveals.
-/
import W375Joint
namespace Layer.Salted
open Joint

variable {I S R H T : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]

abbrev Oracle (S R H : Type) := S → R → H

structure Coins (I S R H : Type) where
  salt : I → S
  label : I → H
  table : Oracle S R H

-- A classical observer may remember everything in its continuations.
inductive Client (I S R H T : Type) where
| done (value : T)
| ask (s : S) (r : R) (next : H → Client I S R H T)
| reveal (i : I) (next : S → R → Client I S R H T)

abbrev C (I S R H T : Type) := Client I S R H T

inductive Budget : Nat → C I S R H T → Prop where
| done {n t} : Budget n (.done t)
| ask {n s r k} : (∀ h, Budget n (k h)) → Budget (n+1) (.ask s r k)
| reveal {n i k} : (∀ s r, Budget n (k s r)) → Budget n (.reveal i k)

def put (o : Oracle S R H) (s : S) (r : R) (h : H) : Oracle S R H :=
  fun x y => if x = s ∧ y = r then h else o x y

def run (rows : I → R) (salt : I → S) (o : Oracle S R H) : C I S R H T → T
| .done t => t
| .ask s r k => run rows salt o (k (o s r))
| .reveal i k => run rows salt o (k (salt i) (rows i))

def simulate (rows : I → R) (salt : I → S) (label : I → H) (o : Oracle S R H) :
    C I S R H T → T
| .done t => t
| .ask s r k => simulate rows salt label o (k (o s r))
| .reveal i k => simulate rows salt label (put o (salt i) (rows i) (label i))
    (k (salt i) (rows i))

-- For a fixed leaf, stop at its first reveal. The guesses made before
-- that point cannot depend on that leaf's salt, even through earlier queries.
def guesses (i : I) (rows : I → R) (salt : I → S) (label : I → H)
    (o : Oracle S R H) : C I S R H T → List S
| .done _ => []
| .ask s r k => s :: guesses i rows salt label o (k (o s r))
| .reveal j k => if j = i then [] else
    guesses i rows salt label (put o (salt j) (rows j) (label j)) (k (salt j) (rows j))


theorem guessLength (i : I) (rows : I → R) (salt : I → S) (label : I → H)
    (o : Oracle S R H) {t : C I S R H T} {n : Nat} (b : Budget n t) :
    (guesses i rows salt label o t).length ≤ n := by
  induction b generalizing o with
  | done => simp [guesses]
  | ask _ ih => simp only [guesses,List.length_cons]; exact Nat.succ_le_succ (ih _ _)
  | reveal _ ih =>
    rw [guesses]; split
    · simp
    · exact ih _ _ _

theorem guessIndependent (i : I) (rows : I → R) (a b : I → S) (label : I → H)
    (o : Oracle S R H) (t : C I S R H T) (eq : ∀ j, j ≠ i → a j = b j) :
    guesses i rows a label o t = guesses i rows b label o t := by
  induction t generalizing o with
  | done => rfl
  | ask s r k ih => simp only [guesses,ih]
  | reveal j k ih =>
    rw [guesses,guesses]; split
    · rfl
    next ne => rw [eq j ne]; exact ih _ _ _

-- The programmed table may differ only at addresses still hidden. Revealing
-- a leaf removes its address from the set of possible differences.
theorem replay (rows : I → R) (salt : I → S) (label : I → H)
    (real ideal : Oracle S R H) (t : C I S R H T)
    (fixed : ∀ i, real (salt i) (rows i) = label i)
    (agree : ∀ s r, real s r ≠ ideal s r →
      ∃ i, s = salt i ∧ r = rows i ∧ salt i ∉ guesses i rows salt label ideal t) :
    run rows salt real t = simulate rows salt label ideal t := by
  induction t generalizing ideal with
  | done => rfl
  | ask s r k ih =>
    have eq : real s r = ideal s r := by
      apply Classical.byContradiction; intro ne
      obtain ⟨i,e,_,avoid⟩ := agree s r ne
      exact avoid (by simp [guesses,e])
    rw [run,simulate,eq]
    apply ih
    intro x y diff
    obtain ⟨i,h,g,avoid⟩ := agree x y diff
    exact ⟨i,h,g,fun m => avoid (List.mem_cons_of_mem _ m)⟩
  | reveal j k ih =>
    rw [run,simulate]
    apply ih
    intro x y diff
    by_cases hit : x = salt j ∧ y = rows j
    · obtain ⟨rfl,rfl⟩ := hit
      exact (diff (by simp [put,fixed])).elim
    rw [put,ite_eq_right hit] at diff
    obtain ⟨i,e,h,avoid⟩ := agree x y diff
    have ne : j ≠ i := by intro he; subst j; exact hit ⟨e,h⟩
    rw [guesses,ite_eq_right ne] at avoid
    exact ⟨i,e,h,avoid⟩

abbrev Observer (I S R H T : Type) := (I → H) → C I S R H T

def actual (rows : I → R) (see : Observer I S R H T) (c : Coins I S R H) : T :=
  run rows c.salt c.table (see (fun j => c.table (c.salt j) (rows j)))

def ideal (rows : I → R) (see : Observer I S R H T) (c : Coins I S R H) : T :=
  simulate rows c.salt c.label c.table (see c.label)

-- Swap each leaf label with the corresponding entry in the random table.
-- Independent extra labels on the real side are never inspected.
def swap (ids : List I) (rows : I → R) (c : Coins I S R H) : Coins I S R H where
  salt := c.salt
  label := fun i => c.table (c.salt i) (rows i)
  table := fun s r =>
    match ids.find? (fun i => decide (s = c.salt i)) with
    | none => c.table s r
    | some i => if r = rows i then c.label i else c.table s r

def forbidden (ids : List I) (rows : I → R) (see : Observer I S R H T)
    (c : Coins I S R H) (i : I) : List S :=
  (ids.erase i).map c.salt ++ guesses i rows c.salt c.label c.table (see c.label)

def safe (ids : List I) (rows : I → R) (see : Observer I S R H T)
    (c : Coins I S R H) :=
  ids.all fun i => decide (c.salt i ∉ forbidden ids rows see c i)

theorem distinct (ids : List I) (all : ∀ i, i ∈ ids) (rows : I → R)
    (see : Observer I S R H T) (c : Coins I S R H)
    (ok : safe ids rows see c = true) (i j : I) (e : c.salt i = c.salt j) : i = j := by
  apply Classical.byContradiction; intro ne
  have ha := List.all_eq_true.mp ok i (all i)
  have avoid : c.salt i ∉ forbidden ids rows see c i := of_decide_eq_true ha
  exact avoid (List.mem_append_left _ (List.mem_map.mpr
    ⟨j,(List.mem_erase_of_ne (Ne.symm ne)).mpr (all j),e.symm⟩))

omit [DecidableEq I] in
theorem installed (ids : List I) (all : ∀ i, i ∈ ids) (rows : I → R)
    (c : Coins I S R H) (inj : ∀ i j, c.salt i = c.salt j → i = j) (j : I) :
    (swap ids rows c).table (c.salt j) (rows j) = c.label j := by
  simp only [swap]
  split
  next miss =>
    have no := List.find?_eq_none.mp miss j (all j)
    simp at no
  next i hit =>
    have e := List.find?_some hit
    have h := inj j i (of_decide_eq_true e)
    subst i; simp

omit [DecidableEq I] in
theorem involution (ids : List I) (all : ∀ i, i ∈ ids) (rows : I → R)
    (c : Coins I S R H) (inj : ∀ i j, c.salt i = c.salt j → i = j) :
    swap ids rows (swap ids rows c) = c := by
  have lab : (swap ids rows (swap ids rows c)).label = c.label :=
    funext (installed ids all rows c inj)
  have tab : (swap ids rows (swap ids rows c)).table = c.table := by
    funext s r
    simp only [swap]
    split
    next miss => split <;> grind
    next i hit =>
      have h := List.find?_some hit
      have e : s = c.salt i := of_decide_eq_true h
      split
      next he => rw [he,e]
      next ne => split <;> grind
  change Coins.mk c.salt (swap ids rows (swap ids rows c)).label
    (swap ids rows (swap ids rows c)).table = c
  rw [lab,tab]

theorem agree (ids : List I) (all : ∀ i, i ∈ ids) (rows : I → R)
    (see : Observer I S R H T) (c : Coins I S R H) (ok : safe ids rows see c = true) :
    actual rows see (swap ids rows c) = ideal rows see c := by
  have fixed := installed ids all rows c (distinct ids all rows see c ok)
  unfold actual ideal
  change run rows c.salt (swap ids rows c).table
    (see (fun i => (swap ids rows c).table (c.salt i) (rows i))) = _
  rw [funext fixed]
  apply replay _ _ _ _ _ _ fixed
  intro s r diff
  simp only [swap] at diff
  split at diff
  · exact (diff rfl).elim
  next i hit =>
    split at diff
    next e =>
      have h := List.find?_some hit
      have a := List.all_eq_true.mp ok i (all i)
      have avoid : c.salt i ∉ forbidden ids rows see c i := of_decide_eq_true a
      exact ⟨i,of_decide_eq_true h,e,fun m => avoid (List.mem_append_right _ m)⟩
    · exact (diff rfl).elim

section Counting
variable {A B : Type}

def pairs (xs : List A) (ys : A → List B) :=
  xs.flatMap fun x => (ys x).map (Prod.mk x)

theorem memPairs {xs : List A} {ys : A → List B} {x : A} {y : B} :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys x := by
  constructor
  · intro h
    obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp m
    cases e
    exact ⟨hu,hv⟩
  · exact fun h => List.mem_flatMap.mpr ⟨x,h.1,List.mem_map.mpr ⟨y,h.2,rfl⟩⟩

theorem distinctPairs (xs : List A) (ys : List B) (dx : xs.Nodup) (dy : ys.Nodup) :
    (pairs xs (fun _ => ys)).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp dx
    rw [pairs,List.flatMap_cons,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) dy),
      ih nd,?_⟩
    intro a ha b hb e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    subst b
    exact fresh (memPairs.mp hb).1

theorem countPairs (xs : List A) (ys : List B) :
    (pairs xs (fun _ => ys)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega

theorem limitPairs (xs : List A) (ys : A → List B) (n : Nat) (h : ∀ x, (ys x).length ≤ n) :
    (pairs xs ys).length ≤ xs.length * n := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    have := h x
    omega

theorem unionCount (ids : List A) (xs : List B) (p : B → A → Bool) (scale bound : Nat)
    (h : ∀ i, scale * hits xs (fun x => !(p x i)) ≤ bound) :
    scale * hits xs (fun x => !(ids.all (p x))) ≤ ids.length * bound := by
  induction ids with
  | nil =>
    have e : xs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [hits,e]
  | cons i ids ih =>
    have split (l : List B) : hits l (fun x => !((i::ids).all (p x))) ≤
        hits l (fun x => !(p x i)) + hits l (fun x => !(ids.all (p x))) := by
      induction l with
      | nil => simp [hits]
      | cons x l ht =>
        cases a : p x i <;> cases b : ids.all (p x) <;>
          simp [hits,a,b] at ht ⊢ <;> omega
    have le := Nat.mul_le_mul_left scale (split xs)
    rw [Nat.mul_add] at le
    rw [List.length_cons,Nat.succ_mul]
    have := h i
    omega
end Counting

-- Resampling one independent salt swaps it with an extra uniform draw.
-- Each bad draw is injected into the list of forbidden guesses for the
-- resampled world. No union over all adaptive branches is needed.
def resample (i : I) (x : Coins I S R H × S) : Coins I S R H × S :=
  ({x.1 with salt := fun j => if j = i then x.2 else x.1.salt j}, x.1.salt i)

omit [DecidableEq S] [DecidableEq R] in
theorem resampleTwice (i : I) (x : Coins I S R H × S) :
    resample i (resample i x) = x := by
  obtain ⟨⟨s,l,o⟩,v⟩ := x
  simp only [resample,ite_true]
  have e : (fun j => if j = i then s i else if j = i then v else s j) = s := by
    funext j; split <;> grind
  rw [e]

theorem stable (ids : List I) (nd : ids.Nodup) (rows : I → R)
    (see : Observer I S R H T) (c : Coins I S R H) (i : I) (s : S) :
    forbidden ids rows see (resample i (c,s)).1 i = forbidden ids rows see c i := by
  have eq (j) (ne : j ≠ i) : (resample i (c,s)).1.salt j = c.salt j := by
    simp [resample,ne]
  have other : (ids.erase i).map (resample i (c,s)).1.salt = (ids.erase i).map c.salt := by
    apply List.map_congr_left
    intro j hj
    exact eq j (by intro e; subst j; exact nd.not_mem_erase hj)
  unfold forbidden
  rw [other,guessIndependent i rows _ c.salt _ _ _ eq]
  rfl

-- A complete duplicate-free list samples the finite table, all labels
-- and all salts independently. There is no assumption of independent queries.
structure Universe (I S R H : Type) where
  ids : List I
  unique : ids.Nodup
  all : ∀ i, i ∈ ids
  salts : List S
  distinctSalts : salts.Nodup
  allSalts : ∀ s, s ∈ salts
  worlds : List (Coins I S R H)
  nd : worlds.Nodup
  complete : ∀ c, c ∈ worlds

-- Both commitments use the same leaf domain. The first labels may affect
-- every second row. The continuation sees only first labels, never the
-- unused table values or the private salts. I indexes both sets of leaves.
structure Plan (I R H : Type) where
  first : I → Bool
  initial : I → R
  later : (I → Option H) → I → R

def Plan.rows (plan : Plan I R H) (labels : I → H) (i : I) : R :=
  if plan.first i then plan.initial i else
    plan.later (fun j => if plan.first j then some (labels j) else none) i

def committed (plan : Plan I R H) (c : Coins I S R H) : I → R :=
  plan.rows (fun j => c.table (c.salt j) (plan.initial j))

def permute (ids : List I) (plan : Plan I R H) (c : Coins I S R H) :=
  swap ids (plan.rows c.label) c

def undo (ids : List I) (plan : Plan I R H) (c : Coins I S R H) :=
  swap ids (committed plan c) c

omit [DecidableEq I] in
theorem realRows (ids : List I) (all : ∀ i, i ∈ ids) (plan : Plan I R H)
    (c : Coins I S R H) (inj : ∀ i j, c.salt i = c.salt j → i = j) :
    committed plan (permute ids plan c) = plan.rows c.label := by
  let d := permute ids plan c
  have e : (fun j => if plan.first j then some (d.table (d.salt j) (plan.initial j)) else none) =
      (fun j => if plan.first j then some (c.label j) else none) := by
    funext j
    split
    next h =>
      have hj : plan.rows c.label j = plan.initial j := by simp [Plan.rows,h]
      rw [← hj]; exact congrArg some (installed ids all (plan.rows c.label) c inj j)
    · rfl
  funext i
  change plan.rows (fun j => d.table (d.salt j) (plan.initial j)) i = _
  simp only [Plan.rows,e]

omit [DecidableEq I] in
theorem undoPermute (ids : List I) (all : ∀ i, i ∈ ids) (plan : Plan I R H)
    (c : Coins I S R H) (inj : ∀ i j, c.salt i = c.salt j → i = j) :
    undo ids plan (permute ids plan c) = c := by
  rw [undo,realRows ids all plan c inj]
  exact involution ids all _ c inj

def actualBoth (plan : Plan I R H) (see : Observer I S R H T) (c : Coins I S R H) : T :=
  actual (committed plan c) see c

def idealBoth (plan : Plan I R H) (see : Observer I S R H T) (c : Coins I S R H) : T :=
  ideal (plan.rows c.label) see c

theorem oneSalt (u : Universe I S R H) (plan : Plan I R H) (see : Observer I S R H T)
    (q : Nat) (budget : ∀ labels, Budget q (see labels)) (i : I) :
    u.salts.length * hits u.worlds (fun c => !decide (c.salt i ∉ forbidden u.ids (plan.rows c.label) see c i)) ≤
      u.worlds.length * (u.ids.length - 1 + q) := by
  let bad := u.worlds.filter fun c => !decide (c.salt i ∉ forbidden u.ids (plan.rows c.label) see c i)
  let source := pairs bad (fun _ => u.salts)
  let targets := fun c => forbidden u.ids (plan.rows c.label) see c i
  have unique : (source.map (resample i)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (distinctPairs bad u.salts
      (List.Nodup.sublist List.filter_sublist u.nd) u.distinctSalts)
    intro a b ne e
    have h := congrArg (resample i) e
    rw [resampleTwice,resampleTwice] at h
    exact ne h
  have sub : source.map (resample i) ⊆ pairs u.worlds targets := by
    intro x hx
    obtain ⟨⟨c,s⟩,h,rfl⟩ := List.mem_map.mp hx
    have m : c ∈ bad := (memPairs.mp h).1
    have hit : c.salt i ∈ forbidden u.ids (plan.rows c.label) see c i := by
      have b := (List.mem_filter.mp m).2
      simpa using b
    apply memPairs.mpr
    refine ⟨u.complete _,?_⟩
    change c.salt i ∈ forbidden u.ids (plan.rows c.label) see (resample i (c,s)).1 i
    rw [stable _ u.unique]; exact hit
  have bound := unique.length_le_of_subset sub
  rw [List.length_map,show source.length = bad.length * u.salts.length from countPairs _ _,
    Nat.mul_comm] at bound
  apply Nat.le_trans bound
  apply limitPairs
  intro c
  simp only [targets,forbidden,List.length_append,List.length_map,
    List.length_erase_of_mem (u.all i)]
  exact Nat.add_le_add (Nat.le_refl _) (guessLength _ _ _ _ _ (budget _))

-- Divide by the number of worlds. With n leaves, q oracle queries and
-- 256-bit independent salts the error is at most n*(n-1+q)/2^256.
theorem saltedBound (u : Universe I S R H) (plan : Plan I R H) (see : Observer I S R H T)
    (q : Nat) (budget : ∀ labels, Budget q (see labels)) (test : T → Bool) :
    Near (u.salts.length * hits u.worlds (test ∘ actualBoth plan see))
      (u.salts.length * hits u.worlds (test ∘ idealBoth plan see))
      (u.ids.length * (u.worlds.length * (u.ids.length - 1 + q))) := by
  have h := coverCount u.worlds u.nd (permute u.ids plan) (fun c => safe u.ids (plan.rows c.label) see c)
    (actualBoth plan see) (idealBoth plan see) (fun _ _ => u.complete _)
    (by
      intro c _ ok
      unfold actualBoth idealBoth
      rw [realRows _ u.all plan c (distinct _ u.all _ _ c ok)]
      exact agree _ u.all _ _ c ok)
    (by
      intro c d _ _ hc hd e
      have a := congrArg (undo u.ids plan) e
      rw [undoPermute _ u.all plan c (distinct _ u.all _ _ c hc),
          undoPermute _ u.all plan d (distinct _ u.all _ _ d hd)] at a
      exact a) test
  have le := unionCount u.ids u.worlds
    (fun c i => decide (c.salt i ∉ forbidden u.ids (plan.rows c.label) see c i)) _ _
    (oneSalt u plan see q budget)
  have a := Nat.mul_le_mul_left u.salts.length h.1
  have b := Nat.mul_le_mul_left u.salts.length h.2
  rw [Nat.mul_add] at a b
  exact ⟨Nat.le_trans a (Nat.add_le_add (Nat.le_refl _) le),
    Nat.le_trans b (Nat.add_le_add (Nat.le_refl _) le)⟩

#print axioms agree
#print axioms oneSalt
#print axioms saltedBound
end Layer.Salted
