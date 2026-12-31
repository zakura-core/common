/-
Multiproof • standalone Lean 4.24.0 • Std, OracleRounds, MerkleOracle
Run LEAN_PATH=<modules> lean -DwarningAsError=true Multiproof.lean

The Rust verifier does not check one Merkle path a row. It checks a
multiproof (`crates/hinoki/src/pcs/commitment.rs`, `verify` and `walk`):
the hashes of the queried leaves, at sorted distinct positions, and a list
of siblings, recomputed level by level to one value that must be the root.
`MerkleOracle` proves extraction for a verifier that checks single paths
(`up`, `Accepts`). This file proves that a multiproof the check accepts
holds, for every queried position, a single path that `Accepts` accepts in
the same memo, with that position's leaf and the turns of its position.
So `MerkleOracle.extraction` applies to every row a multiproof opens.

The model of the check
  `level m L sib`   one level of `walk`. `L` lists the nodes being
                    recomputed at this level, each a position and a value,
                    in the order of the queue. The first node takes the
                    next node as its sibling when its position is even
                    and the next position is the one after it (`paired`);
                    otherwise it takes the next sibling of the list. The
                    parent, at half the position, is the oracle's answer
                    at the node point of the two children, left first.
  `run m k L sib`   `k` levels.
  `MultiAccepts`    the leaves' values are read at their leaf points, the
                    run over the height leaves no sibling unused, and the
                    first value left is the root.

Against the Rust loop
  * The queue `input` holds, at the start of a level, the values of the
    nodes of that level in order; a visit pops the node (and the next one
    if paired) from the front and pushes the parent at the back. After the
    level the queue holds the parents in order. `level` returns that list.
  * `siblings.next()` is the head of `sib`; the list is threaded through
    the levels in the order of the visits, as the iterator is.
  * `position & 1 == 0` puts the node on the left: `nodeP v s`; else
    `nodeP s v`. In `up` that is the turn `false` and the turn `true`.
  * `verify` first asks `siblings.len() == sibling_count(..)`; here the
    run must end with no sibling left, and `runCount` shows the run uses
    exactly `siblingCount` of them, so the two conditions are the same
    (`acceptsCount`).
  * `verify` accepts on `input.front() == Some(&root)`. `MultiAccepts` is
    that condition. For sorted distinct positions below `2^height`, which
    `verify` checks, the queue then holds one value (`runOne`), so every
    queried leaf's path ends at it (`multiSingle`).
  * `verify` refuses an empty list of positions; an empty run leaves no
    first value, so `MultiAccepts` is false too.

What is assumed, as in `MerkleOracle`: the leaf hash and the node hash are
oracle points `leafP row` and `nodeP left right`; a salted leaf's data
includes its salt.
-/
import MerkleOracle

namespace Multiproof
open OracleRounds MerkleOracle
variable {A P R : Type} [DecidableEq P] (leafP : R → P) (nodeP : A → A → P)

/-- The parent of a node at position `p` with value `v` and sibling `s`. -/
def parent (m : List (P × A)) (p : Nat) (v s : A) : Option A :=
  look m (nodeP (if p % 2 = 1 then s else v) (if p % 2 = 1 then v else s))

/-- Put a parent in front of the rest of a level, if both are there. -/
def cons2 (p : Nat) (o : Option A) (k : Option (List (Nat × A) × List A)) :
    Option (List (Nat × A) × List A) :=
  match o, k with
  | some w, some x => some ((p/2,w)::x.1, x.2)
  | _, _ => none

omit [DecidableEq P] in
theorem cons2Some (p : Nat) (o : Option A) (k : Option (List (Nat × A) × List A))
    (L' : List (Nat × A)) (s' : List A) (h : cons2 p o k = some (L',s')) :
    ∃ w L, o = some w ∧ k = some (L,s') ∧ L' = (p/2,w)::L := by
  cases o with
  | none => simp [cons2] at h
  | some w =>
    cases k with
    | none => simp [cons2] at h
    | some x =>
      obtain ⟨L,s⟩ := x
      simp only [cons2,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨w,L,rfl,rfl,rfl⟩

/-- One level of the walk. A node alone takes the head of the siblings. -/
def level (m : List (P × A)) : List (Nat × A) → List A → Option (List (Nat × A) × List A)
  | [], sib => some ([], sib)
  | [(p,v)], sib => cons2 p (sib.head?.bind (parent nodeP m p v)) (some ([], sib.tail))
  | (p,v)::(p',v')::rest, sib =>
      if p % 2 = 0 ∧ p' = p + 1 then
        cons2 p (look m (nodeP v v')) (level m rest sib)
      else
        cons2 p (sib.head?.bind (parent nodeP m p v)) (level m ((p',v')::rest) sib.tail)

/-- Induction over a list two steps at a time, as `level` recurses. -/
theorem pairInd {B : Type} (motive : List B → Prop) (nil : motive [])
    (one : ∀ x, motive [x])
    (two : ∀ x y rest, motive rest → motive (y::rest) → motive (x::y::rest)) :
    ∀ L, motive L := by
  have all : ∀ n, ∀ L : List B, L.length ≤ n → motive L := by
    intro n
    induction n with
    | zero =>
      intro L hL
      match L, hL with
      | [], _ => exact nil
    | succ n ih =>
      intro L hL
      match L, hL with
      | [], _ => exact nil
      | [x], _ => exact one x
      | x::y::rest, hL =>
        simp only [List.length_cons] at hL
        exact two x y rest (ih rest (by omega)) (ih (y::rest) (by simp only [List.length_cons]; omega))
  intro L
  exact all L.length L (Nat.le_refl _)

/-- `k` levels. -/
def run (m : List (P × A)) : Nat → List (Nat × A) → List A → Option (List (Nat × A) × List A)
  | 0, L, sib => some (L, sib)
  | k+1, L, sib =>
      match level nodeP m L sib with
      | none => none
      | some (L',sib') => run m k L' sib'

/-- The values of the queried leaves, read at their leaf points. -/
def hashed (m : List (P × A)) : List (Nat × R) → Option (List (Nat × A))
  | [] => some []
  | (p,r)::rest =>
      match look m (leafP r), hashed m rest with
      | some v, some L => some ((p,v)::L)
      | _, _ => none

/-- The multiproof check accepts: leaves at the positions of `leaves`, a
tree of height `h`, siblings `sib`, root `rt`. -/
def MultiAccepts (m : List (P × A)) (h : Nat) (rt : A) (leaves : List (Nat × R))
    (sib : List A) : Prop :=
  ∃ L L', hashed leafP m leaves = some L ∧ run nodeP m h L sib = some (L',[]) ∧
    L'.head?.map Prod.snd = some rt

/-- The positions of the nodes one level up, and the siblings a level
takes from the list: `walk` on positions alone. -/
def walkLevel : List Nat → List Nat × Nat
  | [] => ([], 0)
  | [p] => ([p/2], 1)
  | p::p'::rest =>
      if p % 2 = 0 ∧ p' = p + 1 then
        ((p/2)::(walkLevel rest).1, (walkLevel rest).2)
      else
        ((p/2)::(walkLevel (p'::rest)).1, (walkLevel (p'::rest)).2 + 1)

/-- `sibling_count`: the siblings `k` levels take. -/
def siblingCount : Nat → List Nat → Nat
  | 0, _ => 0
  | k+1, ps => (walkLevel ps).2 + siblingCount k (walkLevel ps).1

/-- The turns of a position, from the leaf up. -/
def turns : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, p => decide (p % 2 = 1) :: turns k (p/2)

/-! ### One level -/

omit [DecidableEq P] in
theorem headTail (sib : List A) (s : A) (h : sib.head? = some s) :
    sib = s :: sib.tail := by
  cases sib with
  | nil => cases h
  | cons a t =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst h
    rfl

/-- A level reads the positions and the siblings as `walkLevel` says. -/
theorem levelWalk (m : List (P × A)) (L : List (Nat × A)) :
    ∀ (sib : List A) (L' : List (Nat × A)) (sib' : List A),
    level nodeP m L sib = some (L',sib') →
    L'.map Prod.fst = (walkLevel (L.map Prod.fst)).1 ∧
      sib.length = (walkLevel (L.map Prod.fst)).2 + sib'.length := by
  induction L using pairInd with
  | nil =>
    intro sib L' sib' h
    simp only [level,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [walkLevel]
  | one x =>
    obtain ⟨p,v⟩ := x
    intro sib L' sib' h
    obtain ⟨w,L1,ho,hk,rfl⟩ := cons2Some p _ _ L' sib' h
    simp only [Option.some.injEq,Prod.mk.injEq] at hk
    obtain ⟨rfl,rfl⟩ := hk
    cases hs : sib.head? with
    | none => simp [hs] at ho
    | some s =>
      have := headTail sib s hs
      have len : sib.length = sib.tail.length + 1 := by
        conv => lhs; rw [this]
        simp
      simp [walkLevel]
      omega
  | two x y rest ih1 ih2 =>
    obtain ⟨p,v⟩ := x
    obtain ⟨p',v'⟩ := y
    intro sib L' sib' h
    by_cases c : p % 2 = 0 ∧ p' = p + 1
    · simp only [level,c,and_self,if_true] at h
      obtain ⟨w,L1,ho,hk,rfl⟩ := cons2Some p _ _ L' sib' h
      obtain ⟨e1,e2⟩ := ih1 sib L1 sib' hk
      simp [walkLevel,c,e1,e2]
    · simp only [level,c,if_false] at h
      obtain ⟨w,L1,ho,hk,rfl⟩ := cons2Some p _ _ L' sib' h
      obtain ⟨e1,e2⟩ := ih2 sib.tail L1 sib' hk
      cases hs : sib.head? with
      | none => simp [hs] at ho
      | some s =>
        have := headTail sib s hs
        have len : sib.length = sib.tail.length + 1 := by
          conv => lhs; rw [this]
          simp
        simp only [List.map_cons] at e1 e2
        simp only [List.map_cons,walkLevel,c,if_false,e1]
        refine ⟨trivial,?_⟩
        omega

/-- Every node of a level has a sibling value with which the memo answers
its parent, and the parent is in the next level at half the position. -/
theorem levelPath (m : List (P × A)) (L : List (Nat × A)) :
    ∀ (sib : List A) (L' : List (Nat × A)) (sib' : List A),
    level nodeP m L sib = some (L',sib') →
    ∀ x ∈ L, ∃ s w, parent nodeP m x.1 x.2 s = some w ∧ (x.1/2,w) ∈ L' := by
  induction L using pairInd with
  | nil => intro sib L' sib' h x hx; cases hx
  | one x =>
    obtain ⟨p,v⟩ := x
    intro sib L' sib' h
    obtain ⟨w,L1,ho,hk,rfl⟩ := cons2Some p _ _ L' sib' h
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    cases hs : sib.head? with
    | none => simp [hs] at ho
    | some s =>
      rw [hs] at ho
      exact ⟨s,w,ho,by simp⟩
  | two x y rest ih1 ih2 =>
    obtain ⟨p,v⟩ := x
    obtain ⟨p',v'⟩ := y
    intro sib L' sib' h
    by_cases c : p % 2 = 0 ∧ p' = p + 1
    · simp only [level,c,and_self,if_true] at h
      obtain ⟨w,L1,ho,hk,rfl⟩ := cons2Some p _ _ L' sib' h
      obtain ⟨even,next⟩ := c
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨v',w,?_,by simp⟩
        have : ¬ p % 2 = 1 := by omega
        simpa [parent,this] using ho
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨v,w,?_,?_⟩
        · have : p' % 2 = 1 := by omega
          simpa [parent,this] using ho
        · have : p'/2 = p/2 := by omega
          simp [this]
      · obtain ⟨s,w2,hp,hm⟩ := ih1 sib L1 sib' hk x hx
        exact ⟨s,w2,hp,List.mem_cons.mpr (.inr hm)⟩
    · simp only [level,c,if_false] at h
      obtain ⟨w,L1,ho,hk,rfl⟩ := cons2Some p _ _ L' sib' h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · cases hs : sib.head? with
        | none => simp [hs] at ho
        | some s =>
          rw [hs] at ho
          exact ⟨s,w,ho,by simp⟩
      · obtain ⟨t,w2,hp2,hm⟩ := ih2 sib.tail L1 sib' hk x hx
        exact ⟨t,w2,hp2,List.mem_cons.mpr (.inr hm)⟩

/-- A step of `up` is `parent` with the turn of the position. -/
theorem upParent (m : List (P × A)) (p : Nat) (v s w : A) (rest : List (Bool × A))
    (h : parent nodeP m p v s = some w) :
    up nodeP m ((decide (p % 2 = 1),s)::rest) v = up nodeP m rest w := by
  by_cases e : p % 2 = 1
  · have hl : look m (nodeP s v) = some w := by simpa [parent,e] using h
    simp [up,e,hl]
  · have hl : look m (nodeP v s) = some w := by simpa [parent,e] using h
    simp [up,e,hl]

/-! ### Positions stay sorted, and halve -/

/-- The positions one level up are halves of positions of this level. -/
theorem walkMem (ps : List Nat) : ∀ y ∈ (walkLevel ps).1, ∃ x ∈ ps, y = x/2 := by
  induction ps using pairInd with
  | nil => intro y hy; cases hy
  | one p =>
    intro y hy
    simp only [walkLevel,List.mem_singleton] at hy
    exact ⟨p,by simp,hy⟩
  | two p p' rest ih1 ih2 =>
    intro y hy
    by_cases c : p % 2 = 0 ∧ p' = p + 1
    · simp only [walkLevel,c,and_self,if_true] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨p,by simp,rfl⟩
      · obtain ⟨x,hx,e⟩ := ih1 y hy
        exact ⟨x,by simp [hx],e⟩
    · simp only [walkLevel,c,if_false] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨p,by simp,rfl⟩
      · obtain ⟨x,hx,e⟩ := ih2 y hy
        exact ⟨x,List.mem_cons.mpr (.inr hx),e⟩

/-- Sorted distinct positions have sorted distinct parents. -/
theorem walkSorted (ps : List Nat) :
    ps.Pairwise (· < ·) → (walkLevel ps).1.Pairwise (· < ·) := by
  induction ps using pairInd with
  | nil => intro _; exact List.Pairwise.nil
  | one p => intro _; simp [walkLevel]
  | two p p' rest ih1 ih2 =>
    intro sorted
    rw [List.pairwise_cons] at sorted
    obtain ⟨hp,tail⟩ := sorted
    by_cases c : p % 2 = 0 ∧ p' = p + 1
    · simp only [walkLevel,c,and_self,if_true]
      obtain ⟨even,next⟩ := c
      have tail2 := tail
      rw [List.pairwise_cons] at tail2
      obtain ⟨hp',tail'⟩ := tail2
      rw [List.pairwise_cons]
      refine ⟨?_,ih1 tail'⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := walkMem rest y hy
      have := hp' x hx
      omega
    · simp only [walkLevel,c,if_false]
      rw [List.pairwise_cons]
      refine ⟨?_,ih2 tail⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := walkMem (p'::rest) y hy
      have lt := hp x hx
      have first := hp p' (by simp)
      have ge : p' ≤ x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · rw [List.pairwise_cons] at tail
          exact Nat.le_of_lt (tail.1 x hx)
      by_cases even : p % 2 = 0
      · have : p' ≠ p + 1 := fun e => c ⟨even,e⟩
        omega
      · omega

/-- A level of a nonempty list is nonempty. -/
theorem walkNonempty (ps : List Nat) (ne : ps ≠ []) : (walkLevel ps).1 ≠ [] := by
  match ps, ne with
  | [p], _ => simp [walkLevel]
  | p::p'::rest, _ =>
    by_cases c : p % 2 = 0 ∧ p' = p + 1
    · simp [walkLevel,c]
    · simp [walkLevel,c]

/-! ### The run -/

/-- The run uses exactly `siblingCount` siblings. -/
theorem runCount (m : List (P × A)) (k : Nat) (L : List (Nat × A)) (sib : List A)
    (L' : List (Nat × A)) (sib' : List A) (h : run nodeP m k L sib = some (L',sib')) :
    sib.length = siblingCount k (L.map Prod.fst) + sib'.length := by
  induction k generalizing L sib with
  | zero =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [siblingCount]
  | succ k ih =>
    cases hl : level nodeP m L sib with
    | none => simp [run,hl] at h
    | some x =>
      obtain ⟨L1,s1⟩ := x
      have hr : run nodeP m k L1 s1 = some (L',sib') := by simpa [run,hl] using h
      obtain ⟨e1,e2⟩ := levelWalk nodeP m L sib L1 s1 hl
      have := ih L1 s1 hr
      rw [e1] at this
      simp only [siblingCount]
      omega

/-- After `k` levels of sorted distinct positions below `2^k`, one node is
left, at position 0. -/
theorem runOne (m : List (P × A)) (k : Nat) (L : List (Nat × A)) (sib : List A)
    (L' : List (Nat × A)) (sib' : List A) (h : run nodeP m k L sib = some (L',sib'))
    (sorted : (L.map Prod.fst).Pairwise (· < ·)) (small : ∀ x ∈ L, x.1 < 2^k) (ne : L ≠ []) :
    ∃ w, L' = [(0,w)] := by
  induction k generalizing L sib with
  | zero =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    match L, ne with
    | [(p,v)], _ =>
      have := small (p,v) (by simp)
      simp at this
      subst this
      exact ⟨v,rfl⟩
    | (p,v)::(p',v')::rest, _ =>
      have a := small (p,v) (by simp)
      have b := small (p',v') (by simp)
      simp at a b
      subst a b
      simp at sorted
  | succ k ih =>
    cases hl : level nodeP m L sib with
    | none => simp [run,hl] at h
    | some x =>
      obtain ⟨L1,s1⟩ := x
      have hr : run nodeP m k L1 s1 = some (L',sib') := by simpa [run,hl] using h
      obtain ⟨e1,_⟩ := levelWalk nodeP m L sib L1 s1 hl
      refine ih L1 s1 hr ?_ ?_ ?_
      · rw [e1]
        exact walkSorted _ sorted
      · intro y hy
        have : y.1 ∈ L1.map Prod.fst := List.mem_map.mpr ⟨y,hy,rfl⟩
        rw [e1] at this
        obtain ⟨x,hx,e⟩ := walkMem _ _ this
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        have := small z hz
        rw [e, Nat.pow_succ] at *
        omega
      · intro e
        have : (walkLevel (L.map Prod.fst)).1 = [] := by rw [← e1, e]; rfl
        exact walkNonempty _ (by simpa using ne) this

/-- Every node at the start of a run has a path of `k` steps, with the
turns of its position, that `up` follows to a node at the end. -/
theorem runPath (m : List (P × A)) (k : Nat) (L : List (Nat × A)) (sib : List A)
    (L' : List (Nat × A)) (sib' : List A) (h : run nodeP m k L sib = some (L',sib')) :
    ∀ x ∈ L, ∃ path w, path.map Prod.fst = turns k x.1 ∧ up nodeP m path x.2 = some w ∧
      (x.1 / 2^k, w) ∈ L' := by
  induction k generalizing L sib with
  | zero =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    intro x hx
    exact ⟨[],x.2,rfl,rfl,by simpa using hx⟩
  | succ k ih =>
    cases hl : level nodeP m L sib with
    | none => simp [run,hl] at h
    | some y =>
      obtain ⟨L1,s1⟩ := y
      have hr : run nodeP m k L1 s1 = some (L',sib') := by simpa [run,hl] using h
      intro x hx
      obtain ⟨s,w,hp,hm⟩ := levelPath nodeP m L sib L1 s1 hl x hx
      obtain ⟨path,w2,ht,hu,hm2⟩ := ih L1 s1 hr (x.1/2,w) hm
      refine ⟨(decide (x.1 % 2 = 1),s)::path,w2,?_,?_,?_⟩
      · simp only [List.map_cons,turns]
        rw [ht]
      · rw [upParent nodeP m x.1 x.2 s w path hp]
        exact hu
      · have : x.1 / 2 / 2^k = x.1 / 2^(k+1) := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
        rw [← this]
        exact hm2

/-! ### The multiproof as single paths -/

/-- The values `hashed` reads are the memo's answers at the leaf points. -/
theorem hashedMem (m : List (P × A)) (leaves : List (Nat × R)) (L : List (Nat × A))
    (h : hashed leafP m leaves = some L) :
    L.map Prod.fst = leaves.map Prod.fst ∧
      ∀ x ∈ leaves, ∃ v, look m (leafP x.2) = some v ∧ (x.1,v) ∈ L := by
  induction leaves generalizing L with
  | nil =>
    simp only [hashed,Option.some.injEq] at h
    subst h
    exact ⟨rfl,fun x hx => by cases hx⟩
  | cons y rest ih =>
    obtain ⟨p,r⟩ := y
    cases hv : look m (leafP r) with
    | none => simp [hashed,hv] at h
    | some v =>
      cases hr : hashed leafP m rest with
      | none => simp [hashed,hv,hr] at h
      | some L1 =>
        have : L = (p,v)::L1 := by simpa [hashed,hv,hr] using h.symm
        subst this
        obtain ⟨e,mem⟩ := ih L1 hr
        refine ⟨by simp [e],?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v,hv,by simp⟩
        · obtain ⟨u,hu,hm⟩ := mem x hx
          exact ⟨u,hu,List.mem_cons.mpr (.inr hm)⟩

/-- The check and `verify`'s first test: an accepting run uses exactly
`sibling_count` siblings. -/
theorem acceptsCount (m : List (P × A)) (h : Nat) (rt : A) (leaves : List (Nat × R))
    (sib : List A) (acc : MultiAccepts leafP nodeP m h rt leaves sib) :
    sib.length = siblingCount h (leaves.map Prod.fst) := by
  obtain ⟨L,L',hh,hr,_⟩ := acc
  have := runCount nodeP m h L sib L' [] hr
  rw [(hashedMem leafP m leaves L hh).1] at this
  simpa using this

/-- A multiproof the check accepts holds a single path for every queried
position: the verifier of `MerkleOracle` accepts that position's leaf
with it against the same root in the same memo, and its turns are those of
the position. The positions are sorted, distinct and below `2^h`, as
`verify` requires. -/
theorem multiSingle (m : List (P × A)) (h : Nat) (rt : A) (leaves : List (Nat × R))
    (sib : List A) (sorted : (leaves.map Prod.fst).Pairwise (· < ·))
    (small : ∀ x ∈ leaves, x.1 < 2^h)
    (acc : MultiAccepts leafP nodeP m h rt leaves sib) :
    ∀ x ∈ leaves, ∃ path, Accepts leafP nodeP m rt x.2 path ∧
      path.map Prod.fst = turns h x.1 := by
  obtain ⟨L,L',hh,hr,top⟩ := acc
  obtain ⟨epos,mem⟩ := hashedMem leafP m leaves L hh
  intro x hx
  obtain ⟨v,hv,hm⟩ := mem x hx
  have ne : L ≠ [] := by
    intro e
    rw [e] at hm
    cases hm
  have smallL : ∀ y ∈ L, y.1 < 2^h := by
    intro y hy
    have : y.1 ∈ leaves.map Prod.fst := by
      rw [← epos]
      exact List.mem_map.mpr ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := List.mem_map.mp this
    rw [← e]
    exact small z hz
  obtain ⟨w,one⟩ := runOne nodeP m h L sib L' [] hr (by rw [epos]; exact sorted) smallL ne
  rw [one] at top
  simp only [List.head?_cons,Option.map_some,Option.some.injEq] at top
  subst top
  obtain ⟨path,w2,ht,hu,hm2⟩ := runPath nodeP m h L sib L' [] hr (x.1,v) hm
  rw [one] at hm2
  simp only [List.mem_singleton,Prod.mk.injEq] at hm2
  obtain ⟨_,rfl⟩ := hm2
  exact ⟨path,⟨v,hv,hu⟩,ht⟩

#print axioms levelWalk
#print axioms levelPath
#print axioms walkSorted
#print axioms runCount
#print axioms runOne
#print axioms runPath
#print axioms acceptsCount
#print axioms multiSingle
end Multiproof
