/-
# UnsaltSound: the hash-level core of the SOUNDNESS argument for removing the level-0 leaf salts

Hybrid protocol `P_h` (`formal/notes/hybrid.md` sections 1 and 9): the level-0 Merkle leaves lose their
32-byte salt and get a personalisation of their own; level-1 leaves keep their salts.  This file
machine-checks the abstract, hash-level statements a soundness argument for `P_h` needs.  It contains NO
statement about Hinoki's interactive protocol (sumchecks, BitZ, ring switch, BEEP proximity test), about
the Fiat-Shamir transform, or about BLAKE2s.  The soundness of the salted protocol is nowhere proved in
this file (nor, to our knowledge, in the repository).

## Contents (no `sorry`, no `native_decide`, no new axioms)

1. **Path model, binding with an explicit collision extractor.**  `climb`, `Accepts`, `findColl`,
   `binding`, `binding_of_injective`; `position_swap` (what holds when one opening is replayed at another
   position).
2. **Salted leaf hash and the comparison.**  `salted_binding`, `fixedSalt_accepts_iff`,
   `fixedSalt_coll`, `posBound_binding`.
3. **Partial trees (multiproofs), one hash on tagged domains, cross-role confusion.**  `PT`, `pt_binding`,
   `coll_of_comp`, `cross_role`, `tagged_cross`, `pt_compat_or_coll`, `two_tree_binding`.
4. **Counting for a uniformly random function and an adaptive querier.**  `OTree`, `Bad`, `bad_count`,
   `bad_count_nil`, `collision_count`, `fixed_point_hit`, `guess_count`, `natBad_imp_Bad`.
5. **Composition and arithmetic.**  `compose_count`, `soundness_compose`, `W_closed`, `W_two_le`,
   `loss_*`, `verifier_hashes_le`.

What each theorem says about Hinoki, and what it does not, is recorded in the notes
(`formal/notes/us-lean.md`, consolidated in `formal/notes/unsalt-sound.md`) and in the doc-strings below.

## What is NOT in this file

The statement that compares the two protocols, "for every prover against `P_h` there is a prover against
the salted protocol `P` with the same acceptance probability" (`unsalt-sound.md` section 1: a relabelling
of random-oracle inputs, valid when the level-0 and level-1 leaf inputs differ in length), is a PAPER
proof.  It is not formalised here, and no theorem below implies it.  `soundness_compose` is a union
bound whose Hinoki-specific content is its unproved hypothesis `hRed`; it yields the same formula for
`P` and `P_h` and is not a relative statement between them.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace HinokiZK
namespace UnsaltSound

set_option linter.unusedSectionVars false

/-- `IsColl h (a, b)`: the pair `(a, b)` is a collision of `h` (distinct inputs, equal outputs). -/
def IsColl {α β : Type*} (h : α → β) (p : α × α) : Prop := p.1 ≠ p.2 ∧ h p.1 = h p.2

theorem not_isColl_of_injective {α β : Type*} {h : α → β} (hinj : Function.Injective h) (p : α × α) :
    ¬ IsColl h p := fun hc => hc.1 (hinj hc.2)

/-! ## 1. Authentication paths: binding with an explicit collision -/

section Paths

variable {Leaf D : Type*}

/-- An authentication path, listed from the leaf upwards.  An entry `(b, s)` is one level: `s` is the
sibling digest and `b` is the bit of the position at that level (`b = true`: the running node is the
RIGHT child, as in `commitment::verify`: `position & 1 == 1` gives `hash_node(sibling, hash)`). -/
abbrev Path (D : Type*) := List (Bool × D)

/-- The position an authentication path is checked at: its bits, least significant first. -/
def pos (p : Path D) : List Bool := p.map Prod.fst

/-- The input of the node hash at one level. -/
def stepIn (x : D) (e : Bool × D) : D × D := if e.1 then (e.2, x) else (x, e.2)

/-- Fold a running digest up an authentication path. -/
def climb (hN : D × D → D) : D → Path D → D
  | x, [] => x
  | x, e :: p => climb hN (hN (stepIn x e)) p

/-- The verifier's check: leaf `l`, opened along `p` (which fixes the position `pos p`), hashes up to
`root`.  The depth of the tree is the length of `p`. -/
def Accepts (hL : Leaf → D) (hN : D × D → D) (root : D) (l : Leaf) (p : Path D) : Prop :=
  climb hN (hL l) p = root

/-- Two levels are *aligned* if they have the same position bit or the same sibling. -/
def Aligned (e e' : Bool × D) : Prop := e.1 = e'.1 ∨ e.2 = e'.2

theorem stepIn_ne {x y : D} {e e' : Bool × D} (hxy : x ≠ y) (h : Aligned e e') :
    stepIn x e ≠ stepIn y e' := by
  obtain ⟨b, s⟩ := e
  obtain ⟨b', s'⟩ := e'
  rcases h with h | h
  · simp only at h
    subst h
    cases b <;> simp [stepIn, hxy]
  · simp only at h
    subst h
    cases b <;> cases b' <;> simp [stepIn, hxy]
    all_goals
      intro h1 h2
      first | exact hxy (h1.trans h2) | exact hxy (h2.trans h1)

/-- The node-collision extractor: walk two paths upwards from two running digests and return the first
level at which the two node-hash inputs differ while the outputs agree. -/
def nodeColl [DecidableEq D] (hN : D × D → D) : D → D → Path D → Path D → Option ((D × D) × (D × D))
  | x, y, e :: p, e' :: p' =>
    if stepIn x e ≠ stepIn y e' ∧ hN (stepIn x e) = hN (stepIn y e') then
      some (stepIn x e, stepIn y e')
    else nodeColl hN (hN (stepIn x e)) (hN (stepIn y e')) p p'
  | _, _, _, _ => none

/-- If two aligned paths started at DIFFERENT digests reach the same root, `nodeColl` outputs a
collision of the node hash. -/
theorem nodeColl_spec [DecidableEq D] (hN : D × D → D) {p p' : Path D}
    (hal : List.Forall₂ Aligned p p') :
    ∀ x y : D, x ≠ y → climb hN x p = climb hN y p' →
      ∃ c, nodeColl hN x y p p' = some c ∧ IsColl hN c := by
  induction hal with
  | nil => intro x y hxy h; exact absurd h hxy
  | @cons e e' p p' he _ ih =>
    intro x y hxy h
    have hne := stepIn_ne hxy he
    by_cases hc : hN (stepIn x e) = hN (stepIn y e')
    · exact ⟨(stepIn x e, stepIn y e'), by simp [nodeColl, hne, hc], hne, hc⟩
    · obtain ⟨c, h1, h2⟩ := ih _ _ hc h
      exact ⟨c, by simp [nodeColl, hc, h1], h2⟩

theorem aligned_of_pos_eq : ∀ {p p' : Path D}, pos p = pos p' → List.Forall₂ Aligned p p'
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp [pos] at h
  | _ :: _, [], h => by simp [pos] at h
  | e :: p, e' :: p', h => by
    simp only [pos, List.map_cons, List.cons.injEq] at h
    exact List.Forall₂.cons (Or.inl h.1) (aligned_of_pos_eq h.2)

theorem aligned_of_sib_eq : ∀ {p p' : Path D}, p.map Prod.snd = p'.map Prod.snd →
    List.Forall₂ Aligned p p'
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | e :: p, e' :: p', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact List.Forall₂.cons (Or.inr h.1) (aligned_of_sib_eq h.2)

/-- A collision of the leaf hash (`inl`) or of the node hash (`inr`). -/
def IsCollSum (hL : Leaf → D) (hN : D × D → D) : (Leaf × Leaf) ⊕ ((D × D) × (D × D)) → Prop
  | .inl c => IsColl hL c
  | .inr c => IsColl hN c

/-- The collision extractor for two openings: computed from the two openings alone, by evaluating the
two hashes only at points the verifier evaluates. -/
def findColl [DecidableEq D] (hL : Leaf → D) (hN : D × D → D) (l l' : Leaf) (p p' : Path D) :
    Option ((Leaf × Leaf) ⊕ ((D × D) × (D × D))) :=
  if hL l = hL l' then some (.inl (l, l')) else (nodeColl hN (hL l) (hL l') p p').map .inr

/-- **Merkle binding, constructive, any depth.**  Two accepting openings of the same root at the same
position with different leaves: `findColl` returns a collision of the leaf hash or of the node hash. -/
theorem binding [DecidableEq D] (hL : Leaf → D) (hN : D × D → D) {root : D} {l l' : Leaf}
    {p p' : Path D} (h : Accepts hL hN root l p) (h' : Accepts hL hN root l' p')
    (hpos : pos p = pos p') (hne : l ≠ l') :
    ∃ c, findColl hL hN l l' p p' = some c ∧ IsCollSum hL hN c := by
  by_cases hl : hL l = hL l'
  · exact ⟨.inl (l, l'), by simp [findColl, hl], hne, hl⟩
  · obtain ⟨c, h1, h2⟩ := nodeColl_spec hN (aligned_of_pos_eq hpos) _ _ hl (h.trans h'.symm)
    exact ⟨.inr c, by simp [findColl, hl, h1], h2⟩

/-- Binding from collision-freeness (stated with injectivity; `binding` is the version that only uses
the absence of the specific collision it exhibits). -/
theorem binding_of_injective (hL : Leaf → D) (hN : D × D → D) (hLinj : Function.Injective hL)
    (hNinj : Function.Injective hN) {root : D} {l l' : Leaf} {p p' : Path D}
    (h : Accepts hL hN root l p) (h' : Accepts hL hN root l' p') (hpos : pos p = pos p') :
    l = l' := by
  classical
  by_contra hne
  obtain ⟨c, -, hc⟩ := binding hL hN h h' hpos hne
  cases c with
  | inl c => exact not_isColl_of_injective hLinj c hc
  | inr c => exact not_isColl_of_injective hNinj c hc

/-- **Replaying an opening at another position.**  If the same running digest `x` (for instance the
same leaf digest) with the same siblings is accepted at two different positions, then either the node
hash has a collision, or the path passes through a node whose two children are equal (the running
digest below some level equals the sibling supplied at that level).  The second case is not a
collision and can occur in an honest tree with two equal subtrees; it is the exact extent to which the
node chain alone fails to bind the position.  (Binding of the leaf at each fixed position, `binding`,
is unaffected: the verifier chooses the position.) -/
theorem position_swap [DecidableEq D] (hN : D × D → D) :
    ∀ (p p' : Path D) (x : D), p.map Prod.snd = p'.map Prod.snd → pos p ≠ pos p' →
      climb hN x p = climb hN x p' →
      (∃ c, IsColl hN c) ∨ ∃ p₁ e p₂, p = p₁ ++ e :: p₂ ∧ climb hN x p₁ = e.2
  | [], [], _, _, hpos, _ => absurd rfl hpos
  | [], _ :: _, _, hs, _, _ => by simp at hs
  | _ :: _, [], _, hs, _, _ => by simp at hs
  | e :: p, e' :: p', x, hs, hpos, h => by
    simp only [List.map_cons, List.cons.injEq] at hs
    by_cases hb : e.1 = e'.1
    · have hee : e = e' := Prod.ext hb hs.1
      subst hee
      have hpos' : pos p ≠ pos p' := fun hh => hpos (by simp [pos] at hh ⊢; exact hh)
      rcases position_swap hN p p' _ hs.2 hpos' h with hc | ⟨p₁, e₁, p₂, h1, h2⟩
      · exact Or.inl hc
      · exact Or.inr ⟨e :: p₁, e₁, p₂, by simp [h1], h2⟩
    · by_cases hx : x = e.2
      · exact Or.inr ⟨[], e, p, rfl, hx⟩
      · left
        have hne : stepIn x e ≠ stepIn x e' := by
          obtain ⟨b, s⟩ := e
          obtain ⟨b', s'⟩ := e'
          simp only at hb hs hx
          obtain ⟨rfl, -⟩ := hs
          cases b <;> cases b' <;> simp_all [stepIn]
        by_cases hc : hN (stepIn x e) = hN (stepIn x e')
        · exact ⟨(_, _), hne, hc⟩
        · obtain ⟨c, -, h2⟩ := nodeColl_spec hN (aligned_of_sib_eq hs.2) _ _ hc h
          exact ⟨c, h2⟩

end Paths

/-! ## 2. Salted leaves and the comparison -/

section Salted

variable {Leaf D Salt : Type*}

/-- The salted verifier's check: the leaf digest is `hLs (salt, leaf)`; the salt is supplied by the
prover in the opening and enters no other check. -/
def AcceptsS (hLs : Salt × Leaf → D) (hN : D × D → D) (root : D) (s : Salt) (l : Leaf)
    (p : Path D) : Prop :=
  Accepts hLs hN root (s, l) p

/-- **Binding of the salted tree**: two accepting openings at one position with different leaves, with
ANY two salts, give a collision of the salted leaf hash on `(salt, leaf)` pairs or of the node hash.
No hypothesis on how the salts were produced is used. -/
theorem salted_binding [DecidableEq D] (hLs : Salt × Leaf → D) (hN : D × D → D) {root : D}
    {s s' : Salt} {l l' : Leaf} {p p' : Path D} (h : AcceptsS hLs hN root s l p)
    (h' : AcceptsS hLs hN root s' l' p') (hpos : pos p = pos p') (hne : l ≠ l') :
    ∃ c, findColl hLs hN (s, l) (s', l') p p' = some c ∧ IsCollSum hLs hN c :=
  binding hLs hN h h' hpos (fun hh => hne (Prod.ext_iff.mp hh).2)

/-- The unsalted tree whose leaf hash is the salted leaf hash at a FIXED salt `s₀` accepts exactly the
salted openings that carry the salt `s₀`: its verifier is the salted verifier with the prover's salt
field forced to a constant. -/
theorem fixedSalt_accepts_iff (hLs : Salt × Leaf → D) (hN : D × D → D) (s₀ : Salt) (root : D)
    (l : Leaf) (p : Path D) :
    Accepts (fun l => hLs (s₀, l)) hN root l p ↔ AcceptsS hLs hN root s₀ l p := Iff.rfl

/-- A collision of the fixed-salt leaf hash is a collision of the salted leaf hash: the hypothesis used
for binding of that unsalted tree is implied by the hypothesis used for the salted tree. -/
theorem fixedSalt_coll (hLs : Salt × Leaf → D) (s₀ : Salt) {c : Leaf × Leaf}
    (hc : IsColl (fun l => hLs (s₀, l)) c) : IsColl hLs ((s₀, c.1), (s₀, c.2)) :=
  ⟨fun hh => hc.1 (Prod.ext_iff.mp hh).2, hc.2⟩

/-- **Position-bound unsalted leaf** (the leaf of `hybrid.md` (H1): hash of `tag(i) || row`).  The
verifier recomputes the leaf digest from the position it queries and the opened row.  Two accepted rows
at one position give a collision of the position-bound leaf hash on `(position, row)` pairs with the
same position component, or a node collision. -/
theorem posBound_binding [DecidableEq D] {Row : Type*} (hLp : List Bool × Row → D) (hN : D × D → D)
    {root : D} {v v' : Row} {p p' : Path D} (h : Accepts hLp hN root (pos p, v) p)
    (h' : Accepts hLp hN root (pos p', v') p') (hpos : pos p = pos p') (hne : v ≠ v') :
    ∃ c, findColl hLp hN (pos p, v) (pos p', v') p p' = some c ∧ IsCollSum hLp hN c :=
  binding hLp hN h h' hpos (fun hh => hne (Prod.ext_iff.mp hh).2)

end Salted

/-! ## 3. Partial trees (multiproofs), one hash on tagged domains, cross-role confusion -/

section PartialTrees

variable {Leaf D : Type*}

/-- A partially revealed binary hash tree: a bare digest (a sibling supplied in a proof), an opened
leaf, or an internal node.  A multiproof for several positions determines such an object (the
verifier's `walk` evaluates its root).  No depth or shape restriction. -/
inductive PT (Leaf D : Type*) where
  | dig : D → PT Leaf D
  | leaf : Leaf → PT Leaf D
  | node : PT Leaf D → PT Leaf D → PT Leaf D

/-- The root digest of a partial tree. -/
def PT.root (hL : Leaf → D) (hN : D × D → D) : PT Leaf D → D
  | .dig d => d
  | .leaf l => hL l
  | .node a b => hN (a.root hL hN, b.root hL hN)

/-- The opened leaf at a position given from the ROOT downwards (`true` = right child), if the partial
tree has an opened leaf exactly there. -/
def PT.leafAt : PT Leaf D → List Bool → Option Leaf
  | .leaf l, [] => some l
  | .node a b, c :: p => if c then b.leafAt p else a.leafAt p
  | _, _ => none

/-- **Binding for partial trees (multiproofs).**  Two partial trees with the same root that both open
a leaf at the same position, with different leaves: the leaf hash or the node hash has a collision. -/
theorem pt_binding (hL : Leaf → D) (hN : D × D → D) :
    ∀ (p : List Bool) (t t' : PT Leaf D) (l l' : Leaf), t.root hL hN = t'.root hL hN →
      t.leafAt p = some l → t'.leafAt p = some l' → l ≠ l' →
      (∃ c, IsColl hL c) ∨ ∃ c, IsColl hN c := by
  intro p
  induction p with
  | nil =>
    intro t t' l l' hr h h' hne
    cases t <;> cases t' <;> simp [PT.leafAt] at h h'
    subst h; subst h'
    exact Or.inl ⟨(_, _), hne, hr⟩
  | cons c p ih =>
    intro t t' l l' hr h h' hne
    cases t with
    | dig d => simp [PT.leafAt] at h
    | leaf x => simp [PT.leafAt] at h
    | node a b =>
      cases t' with
      | dig d => simp [PT.leafAt] at h'
      | leaf x => simp [PT.leafAt] at h'
      | node a' b' =>
        simp only [PT.root] at hr
        by_cases heq : (a.root hL hN, b.root hL hN) = (a'.root hL hN, b'.root hL hN)
        · simp only [Prod.mk.injEq] at heq
          cases c
          · simp only [PT.leafAt, Bool.false_eq_true, ite_false] at h h'
            exact ih a a' l l' heq.1 h h' hne
          · simp only [PT.leafAt, ite_true] at h h'
            exact ih b b' l l' heq.2 h h' hne
        · exact Or.inr ⟨(_, _), heq, hr⟩

/-- A collision of `H ∘ enc` with `enc` injective is a collision of `H`. -/
theorem coll_of_comp {I α : Type*} (H : I → D) (enc : α → I) (hinj : Function.Injective enc)
    {c : α × α} (hc : IsColl (H ∘ enc) c) : IsColl H (enc c.1, enc c.2) :=
  ⟨fun hh => hc.1 (hinj hh), hc.2⟩

/-- **Cross-role confusion is a collision.**  If two roles use one function `H` through encodings with
disjoint ranges, a digest that is valid in both roles is a collision of `H` on distinct inputs. -/
theorem cross_role {I α β : Type*} (H : I → D) (enc₁ : α → I) (enc₂ : β → I)
    (hdisj : ∀ a b, enc₁ a ≠ enc₂ b) {a : α} {b : β} (h : H (enc₁ a) = H (enc₂ b)) :
    IsColl H (enc₁ a, enc₂ b) := ⟨hdisj a b, h⟩

/-- The same for a hash on `(tag, message)` pairs (tag = personalisation): equal digests under two
different tags are a collision of the tagged hash, whatever the two messages are (equal messages
included). -/
theorem tagged_cross {Tag Msg : Type*} (H : Tag × Msg → D) {t t' : Tag} (ht : t ≠ t') (m m' : Msg)
    (h : H (t, m) = H (t', m')) : IsColl H ((t, m), (t', m')) :=
  ⟨fun hh => ht (Prod.ext_iff.mp hh).1, h⟩

/-- Two partial trees are *compatible*: wherever both are explicit they have the same shape and the
same leaves (a bare digest is compatible with anything). -/
def PT.Compat : PT Leaf D → PT Leaf D → Prop
  | .dig _, _ => True
  | _, .dig _ => True
  | .leaf l, .leaf l' => l = l'
  | .node a b, .node a' b' => PT.Compat a a' ∧ PT.Compat b b'
  | _, _ => False

/-- **Shape and content binding under one domain-separated hash.**  Leaf hash and node hash are `H`
composed with injective encodings of disjoint ranges.  Two partial trees of ARBITRARY shapes with the
same root are compatible, or `H` has a collision.  In particular a leaf cannot stand where the other
tree has an internal node (no depth assumption is used), and opened leaves at the same place agree. -/
theorem pt_compat_or_coll {I : Type*} (H : I → D) (encL : Leaf → I) (encN : D × D → I)
    (hLinj : Function.Injective encL) (hNinj : Function.Injective encN)
    (hdisj : ∀ l n, encL l ≠ encN n) :
    ∀ t t' : PT Leaf D, t.root (H ∘ encL) (H ∘ encN) = t'.root (H ∘ encL) (H ∘ encN) →
      PT.Compat t t' ∨ ∃ c, IsColl H c := by
  intro t
  induction t with
  | dig d => intro t' _; exact Or.inl (by cases t' <;> simp [PT.Compat])
  | leaf l =>
    intro t' hr
    cases t' with
    | dig d => exact Or.inl (by simp [PT.Compat])
    | leaf l' =>
      by_cases hl : l = l'
      · exact Or.inl (by simp [PT.Compat, hl])
      · exact Or.inr ⟨(encL l, encL l'), fun hh => hl (hLinj hh), hr⟩
    | node a' b' => exact Or.inr ⟨(_, _), cross_role H encL encN hdisj hr⟩
  | node a b iha ihb =>
    intro t' hr
    cases t' with
    | dig d => exact Or.inl (by simp [PT.Compat])
    | leaf l' => exact Or.inr ⟨(_, _), (cross_role H encL encN hdisj hr.symm)⟩
    | node a' b' =>
      simp only [PT.root, Function.comp] at hr
      by_cases heq : (a.root (H ∘ encL) (H ∘ encN), b.root (H ∘ encL) (H ∘ encN))
          = (a'.root (H ∘ encL) (H ∘ encN), b'.root (H ∘ encL) (H ∘ encN))
      · simp only [Prod.mk.injEq] at heq
        rcases iha a' heq.1 with ha | hc
        · rcases ihb b' heq.2 with hb | hc
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr hc
        · exact Or.inr hc
      · exact Or.inr ⟨(_, _), fun hh => heq (hNinj hh), hr⟩

/-- **Both trees of `P_h` under one hash.**  One function `H`; the unsalted level-0 leaf, the salted
level-1 leaf and the node are three roles with injective encodings (`encB`, `encA`, `encN`).  A break
of binding of the level-0 tree (unsalted) or of the level-1 tree (salted) by two openings at one
position is, in both cases, a collision of the same `H`: the unsalted tree adds no hypothesis of a new
kind, only `H` on the range of `encB`. -/
theorem two_tree_binding [DecidableEq D] {I Row₀ Row₁ Salt : Type*} (H : I → D)
    (encB : Row₀ → I) (encA : Salt × Row₁ → I) (encN : D × D → I)
    (hB : Function.Injective encB) (hA : Function.Injective encA) (hN : Function.Injective encN) :
    (∀ (root : D) (v v' : Row₀) (p p' : Path D),
        Accepts (H ∘ encB) (H ∘ encN) root v p → Accepts (H ∘ encB) (H ∘ encN) root v' p' →
        pos p = pos p' → v ≠ v' → ∃ c, IsColl H c) ∧
    (∀ (root : D) (s s' : Salt) (v v' : Row₁) (p p' : Path D),
        AcceptsS (H ∘ encA) (H ∘ encN) root s v p → AcceptsS (H ∘ encA) (H ∘ encN) root s' v' p' →
        pos p = pos p' → v ≠ v' → ∃ c, IsColl H c) := by
  constructor
  · intro root v v' p p' h h' hpos hne
    obtain ⟨c, -, hc⟩ := binding _ _ h h' hpos hne
    cases c with
    | inl c => exact ⟨_, coll_of_comp H encB hB hc⟩
    | inr c => exact ⟨_, coll_of_comp H encN hN hc⟩
  · intro root s s' v v' p p' h h' hpos hne
    obtain ⟨c, -, hc⟩ := salted_binding _ _ h h' hpos hne
    cases c with
    | inl c => exact ⟨_, coll_of_comp H encA hA hc⟩
    | inr c => exact ⟨_, coll_of_comp H encN hN hc⟩

end PartialTrees

/-! ## 4. A uniformly random function and an adaptive querier: counting -/

section Counting

open Finset
open scoped Classical

/-- A deterministic adaptive oracle algorithm with output in `α`. -/
inductive OTree (X D α : Type*) where
  | done : α → OTree X D α
  | query : X → (D → OTree X D α) → OTree X D α

variable {X D α : Type*}

/-- The output of the algorithm when the oracle is `f`. -/
def OTree.run (f : X → D) : OTree X D α → α
  | .done a => a
  | .query r k => (k (f r)).run f

/-- The points queried, in order (with repetitions), when the oracle is `f`. -/
def OTree.queried (f : X → D) : OTree X D α → List X
  | .done _ => []
  | .query r k => r :: (k (f r)).queried f

/-- At most `n` queries on every branch. -/
def OTree.DepthLE : OTree X D α → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ k, n + 1 => ∀ d, (k d).DepthLE n

/-- A query history: the points asked so far with the answers received. -/
abbrev Hist (X D : Type*) := List (X × D)

/-- The oracle `f` is consistent with the history. -/
def Agree (h : Hist X D) (f : X → D) : Prop := ∀ e ∈ h, f e.1 = e.2

/-- The digests a FRESH answer must avoid: every earlier answer, and every digest *mentioned* by an
earlier query or by the query itself.  `ment x` is the list of digests that occur inside the oracle
input `x` and whose preimages matter (for a Merkle node query: its two children; for a transcript
query: the roots it absorbs; for a leaf query: nothing). -/
def forb (ment : X → List D) (h : Hist X D) (r : X) : List D :=
  h.map Prod.snd ++ h.flatMap (fun e => ment e.1) ++ ment r

/-- **The bad event of a run**, relative to a history `h`: at some FRESH query (a point not asked
before) the answer equals an earlier answer or a digest mentioned by an earlier query or by this
query.  Repeated queries are skipped. -/
def Bad (ment : X → List D) (f : X → D) : OTree X D α → Hist X D → Prop
  | .done _, _ => False
  | .query r k, h =>
    if r ∈ h.map Prod.fst then Bad ment f (k (f r)) h
    else f r ∈ forb ment h r ∨ Bad ment f (k (f r)) ((r, f r) :: h)

/-- The weight of the bound: `W m q s = Σ_{k < q} ((1 + m) (s + k) + m)`. -/
def W (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, s => (s + m * s + m) + W m q (s + 1)

theorem W_le_succ_hist (m : ℕ) : ∀ q s, W m q s ≤ W m q (s + 1)
  | 0, _ => le_rfl
  | q + 1, s => by
    have := W_le_succ_hist m q (s + 1)
    simp only [W]
    nlinarith

theorem W_le_succ (m q s : ℕ) : W m q s ≤ W m (q + 1) s := by
  have := W_le_succ_hist m q s
  simp only [W]
  omega

/-- Closed form: `2 W m q s + (1 + m) q = 2 q (s + m s + m) + (1 + m) q²`. -/
theorem W_closed (m : ℕ) : ∀ q s, 2 * W m q s + (1 + m) * q = 2 * q * (s + m * s + m) + (1 + m) * q * q
  | 0, _ => by simp [W]
  | q + 1, s => by
    have := W_closed m q (s + 1)
    simp only [W]
    nlinarith

variable [Fintype X] [DecidableEq X] [Fintype D]

theorem agree_cons (h : Hist X D) (r : X) (d : D) (f : X → D) :
    Agree ((r, d) :: h) f ↔ f r = d ∧ Agree h f := by
  simp [Agree]

/-- Splitting the oracles consistent with `h` by their value at `r`. -/
theorem card_split (h : Hist X D) (r : X) (P : (X → D) → Prop) :
    (univ.filter (fun f : X → D => Agree h f ∧ P f)).card
      = ∑ d : D, (univ.filter (fun f : X → D => Agree ((r, d) :: h) f ∧ P f)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : X → D => f r) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, agree_cons]
  tauto

theorem agree_update (h : Hist X D) (r : X) (hr : r ∉ h.map Prod.fst) (f : X → D) (d : D) :
    Agree h (Function.update f r d) ↔ Agree h f := by
  have key : ∀ e ∈ h, e.1 ≠ r := fun e he heq => hr (List.mem_map.mpr ⟨e, he, heq⟩)
  constructor
  · intro hA e he
    have := hA e he
    rwa [Function.update_of_ne (key e he)] at this
  · intro hA e he
    rw [Function.update_of_ne (key e he)]
    exact hA e he

/-- For a fresh point, the classes "consistent with `h` and `f r = d`" all have the same size. -/
theorem card_class_eq (h : Hist X D) (r : X) (hr : r ∉ h.map Prod.fst) (d d' : D) :
    (univ.filter (fun f : X → D => Agree ((r, d) :: h) f)).card
      = (univ.filter (fun f : X → D => Agree ((r, d') :: h) f)).card := by
  refine Finset.card_bij' (fun f _ => Function.update f r d') (fun f _ => Function.update f r d)
    ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, agree_cons] at hf ⊢
    exact ⟨by simp, (agree_update h r hr f d').mpr hf.2⟩
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, agree_cons] at hf ⊢
    exact ⟨by simp, (agree_update h r hr f d).mpr hf.2⟩
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, agree_cons] at hf
    simp [← hf.1]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, agree_cons] at hf
    simp [← hf.1]

/-- For a fresh point `r`: `|D| * #{f consistent with (r, d) :: h} = #{f consistent with h}`. -/
theorem card_class_mul (h : Hist X D) (r : X) (hr : r ∉ h.map Prod.fst) (d : D) :
    (univ.filter (fun f : X → D => Agree ((r, d) :: h) f)).card * Fintype.card D
      = (univ.filter (fun f : X → D => Agree h f)).card := by
  have h1 := card_split h r (fun _ => True)
  simp only [and_true] at h1
  rw [h1, Finset.sum_congr rfl (fun d' _ => card_class_eq h r hr d' d)]
  simp [mul_comm]

theorem card_mem_list_le (L : List D) : (univ.filter (fun d : D => d ∈ L)).card ≤ L.length := by
  have : univ.filter (fun d : D => d ∈ L) ⊆ L.toFinset := by
    intro d hd
    simpa using hd
  exact (Finset.card_le_card this).trans (List.toFinset_card_le L)

theorem length_flatMap_le (ment : X → List D) (m : ℕ) (hm : ∀ x, (ment x).length ≤ m) :
    ∀ h : Hist X D, (h.flatMap (fun e => ment e.1)).length ≤ m * h.length
  | [] => by simp
  | e :: h => by
    have := length_flatMap_le ment m hm h
    have := hm e.1
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

theorem forb_length_le (ment : X → List D) (m : ℕ) (hm : ∀ x, (ment x).length ≤ m) (h : Hist X D)
    (r : X) : (forb ment h r).length ≤ h.length + m * h.length + m := by
  have := length_flatMap_le ment m hm h
  have := hm r
  simp only [forb, List.length_append, List.length_map]
  omega

/-- **Counting the bad event, conditionally on a history.**  For an algorithm making at most `q`
queries and a history `h`: among the oracles consistent with `h`, the fraction for which the run is
bad is at most `W m q |h| / |D|`. -/
theorem bad_count (ment : X → List D) (m : ℕ) (hm : ∀ x, (ment x).length ≤ m) :
    ∀ (t : OTree X D α) (q : ℕ) (h : Hist X D), t.DepthLE q →
      (univ.filter (fun f : X → D => Agree h f ∧ Bad ment f t h)).card * Fintype.card D
        ≤ W m q h.length * (univ.filter (fun f : X → D => Agree h f)).card := by
  intro t
  induction t with
  | done a => intro q h _; simp [Bad]
  | query r k ih =>
    intro q h hd
    cases q with
    | zero => exact absurd hd (by simp [OTree.DepthLE])
    | succ q =>
      by_cases hr : r ∈ h.map Prod.fst
      · obtain ⟨⟨r', d₀⟩, he, rfl⟩ := List.mem_map.mp hr
        have hcongr : univ.filter (fun f : X → D => Agree h f ∧ Bad ment f (.query r' k) h)
            = univ.filter (fun f : X → D => Agree h f ∧ Bad ment f (k d₀) h) := by
          refine Finset.filter_congr fun f _ => ?_
          constructor
          · rintro ⟨hA, hB⟩
            have hf : f r' = d₀ := hA _ he
            simp only [Bad, hr, ite_true, hf] at hB
            exact ⟨hA, hB⟩
          · rintro ⟨hA, hB⟩
            have hf : f r' = d₀ := hA _ he
            refine ⟨hA, ?_⟩
            simp only [Bad, hr, ite_true, hf]
            exact hB
        rw [hcongr]
        exact (ih d₀ q h (hd d₀)).trans (Nat.mul_le_mul_right _ (W_le_succ m q h.length))
      · set N := (univ.filter (fun f : X → D => Agree h f)).card with hN
        set c : D → ℕ := fun d => (univ.filter (fun f : X → D => Agree ((r, d) :: h) f)).card
          with hc
        have hcN : ∀ d, c d * Fintype.card D = N := fun d => card_class_mul h r hr d
        -- per-class bound
        have hclass : ∀ d : D,
            (univ.filter (fun f : X → D =>
                Agree ((r, d) :: h) f ∧ Bad ment f (.query r k) h)).card
              ≤ (if d ∈ forb ment h r then c d else 0)
                + (univ.filter (fun f : X → D =>
                    Agree ((r, d) :: h) f ∧ Bad ment f (k d) ((r, d) :: h))).card := by
          intro d
          by_cases hdf : d ∈ forb ment h r
          · simp only [hdf, ite_true]
            exact (Finset.card_le_card (fun f hf => by
              simp only [mem_filter, mem_univ, true_and] at hf ⊢
              exact hf.1)).trans (Nat.le_add_right _ _)
          · simp only [hdf, ite_false, zero_add]
            refine Finset.card_le_card fun f hf => ?_
            simp only [mem_filter, mem_univ, true_and] at hf ⊢
            obtain ⟨hA, hB⟩ := hf
            have hf : f r = d := ((agree_cons h r d f).mp hA).1
            simp only [Bad, hr, ite_false, hf] at hB
            rcases hB with hB | hB
            · exact absurd hB hdf
            · exact ⟨hA, hB⟩
        have hsub : ∀ d : D,
            (univ.filter (fun f : X → D =>
                Agree ((r, d) :: h) f ∧ Bad ment f (k d) ((r, d) :: h))).card * Fintype.card D
              ≤ W m q (h.length + 1) * c d := fun d => by
          simpa using ih d q ((r, d) :: h) (hd d)
        have hforb : ∑ d : D, (if d ∈ forb ment h r then c d else 0) * Fintype.card D
            ≤ (h.length + m * h.length + m) * N := by
          have : ∀ d : D, (if d ∈ forb ment h r then c d else 0) * Fintype.card D
              = if d ∈ forb ment h r then N else 0 := by
            intro d
            by_cases hdf : d ∈ forb ment h r <;> simp [hdf, hcN d]
          rw [Finset.sum_congr rfl (fun d _ => this d), ← Finset.sum_filter, Finset.sum_const,
            smul_eq_mul]
          exact Nat.mul_le_mul_right _
            ((card_mem_list_le _).trans (forb_length_le ment m hm h r))
        have hWsum : ∑ d : D, W m q (h.length + 1) * c d * Fintype.card D
            = W m q (h.length + 1) * N * Fintype.card D := by
          have : ∀ d : D, W m q (h.length + 1) * c d * Fintype.card D
              = W m q (h.length + 1) * N := fun d => by rw [mul_assoc, hcN d]
          rw [Finset.sum_congr rfl (fun d _ => this d), Finset.sum_const, smul_eq_mul]
          simp [mul_comm]
        rw [card_split h r, Finset.sum_mul]
        have hstep : ∑ d : D, (univ.filter (fun f : X → D =>
              Agree ((r, d) :: h) f ∧ Bad ment f (.query r k) h)).card * Fintype.card D
            ≤ ∑ d : D, ((if d ∈ forb ment h r then c d else 0) * Fintype.card D
                + W m q (h.length + 1) * c d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          calc _ ≤ ((if d ∈ forb ment h r then c d else 0)
                + (univ.filter (fun f : X → D =>
                    Agree ((r, d) :: h) f ∧ Bad ment f (k d) ((r, d) :: h))).card)
                  * Fintype.card D := Nat.mul_le_mul_right _ (hclass d)
            _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left (hsub d) _
        have hWsum' : ∑ d : D, W m q (h.length + 1) * c d = W m q (h.length + 1) * N := by
          rw [← Finset.mul_sum]
          congr 1
          have h1 := card_split h r (fun _ => True)
          simp only [and_true] at h1
          exact h1.symm
        calc _ ≤ _ := hstep
          _ = ∑ d : D, (if d ∈ forb ment h r then c d else 0) * Fintype.card D
                + W m q (h.length + 1) * N := by rw [Finset.sum_add_distrib, hWsum']
          _ ≤ (h.length + m * h.length + m) * N + W m q (h.length + 1) * N :=
              Nat.add_le_add_right hforb _
          _ = W m (q + 1) h.length * N := by simp only [W]; ring

theorem agree_nil (f : X → D) : Agree ([] : Hist X D) f := by simp [Agree]

/-- **The bad event for a run from the empty history.**  A uniformly random `f : X → D`, an adaptive
algorithm with at most `q` queries, at most `m` mentioned digests per query:
`Pr[Bad] ≤ ((1 + m) q (q - 1) / 2 + m q) / |D|`, in the form
`2 |D| #Bad + (1 + m) q #F ≤ ((1 + m) q² + 2 m q) #F`. -/
theorem bad_count_nil (ment : X → List D) (m : ℕ) (hm : ∀ x, (ment x).length ≤ m)
    (t : OTree X D α) (q : ℕ) (hd : t.DepthLE q) :
    2 * ((univ.filter (fun f : X → D => Bad ment f t [])).card * Fintype.card D)
        + (1 + m) * q * Fintype.card (X → D)
      ≤ ((1 + m) * q * q + 2 * m * q) * Fintype.card (X → D) := by
  have h := bad_count ment m hm t q [] hd
  simp only [agree_nil, true_and, List.length_nil, filter_true, card_univ] at h
  have hW := W_closed m q 0
  simp only [mul_zero, add_zero, zero_add] at hW
  have : 2 * W m q 0 * Fintype.card (X → D) + (1 + m) * q * Fintype.card (X → D)
      = ((1 + m) * q * q + 2 * m * q) * Fintype.card (X → D) := by
    rw [← add_mul, hW]; ring_nf
  nlinarith

/-- **A natural sufficient condition for `Bad`.**  If some point `y`, at its first query (`y ∉ l₁`,
`y` not in the history), receives an answer that equals the value of `f` at an earlier point, or is
mentioned by an earlier point or by `y` itself, then the run is bad. -/
theorem natBad_imp_Bad (ment : X → List D) (f : X → D) :
    ∀ (t : OTree X D α) (h : Hist X D) (l₁ l₂ : List X) (y : X), Agree h f →
      t.queried f = l₁ ++ y :: l₂ → y ∉ h.map Prod.fst → y ∉ l₁ →
      ((∃ x, (x ∈ h.map Prod.fst ∨ x ∈ l₁) ∧ f y = f x) ∨
        (∃ x, (x ∈ h.map Prod.fst ∨ x ∈ l₁ ∨ x = y) ∧ f y ∈ ment x)) →
      Bad ment f t h := by
  intro t
  induction t with
  | done a => intro h l₁ l₂ y _ hq; simp [OTree.queried] at hq
  | query r k ih =>
    intro h l₁ l₂ y hA hq hyh hyl hev
    simp only [OTree.queried] at hq
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      simp only [Bad, hyh, ite_false]
      left
      simp only [forb, List.mem_append, List.mem_map, List.mem_flatMap]
      rcases hev with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
      · rcases hx with hx | hx
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact Or.inl (Or.inl ⟨e, he, by rw [hfx]; exact (hA e he).symm⟩)
        · simp at hx
      · rcases hx with hx | hx | hx
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact Or.inl (Or.inr ⟨e, he, hfx⟩)
        · simp at hx
        · subst hx; exact Or.inr hfx
    | cons a l₁ =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      have hya : y ≠ r := fun hh => hyl (by simp [hh])
      have hyl' : y ∉ l₁ := fun hh => hyl (by simp [hh])
      by_cases hr : r ∈ h.map Prod.fst
      · simp only [Bad, hr, ite_true]
        refine ih (f r) h l₁ l₂ y hA hq hyh hyl' ?_
        rcases hev with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
        · left
          refine ⟨x, ?_, hfx⟩
          rcases hx with hx | hx
          · exact Or.inl hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl hr
            · exact Or.inr hx
        · right
          refine ⟨x, ?_, hfx⟩
          rcases hx with hx | hx | hx
          · exact Or.inl hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl hr
            · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr hx)
      · simp only [Bad, hr, ite_false]
        right
        have hA' : Agree ((r, f r) :: h) f := (agree_cons h r (f r) f).mpr ⟨rfl, hA⟩
        have hyh' : y ∉ ((r, f r) :: h).map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hya, hyh⟩
        refine ih (f r) _ l₁ l₂ y hA' hq hyh' hyl' ?_
        rcases hev with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
        · left
          refine ⟨x, ?_, hfx⟩
          rcases hx with hx | hx
          · exact Or.inl (by simp [hx])
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl (by simp)
            · exact Or.inr hx
        · right
          refine ⟨x, ?_, hfx⟩
          rcases hx with hx | hx | hx
          · exact Or.inl (by simp [hx])
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr hx)

/-- Two distinct members of a list: one of them has its first occurrence after an occurrence of the
other. -/
theorem first_occurrence_split {β : Type*} : ∀ (L : List β) (x y : β), x ∈ L → y ∈ L → x ≠ y →
    ∃ l₁ z l₂, L = l₁ ++ z :: l₂ ∧ z ∉ l₁ ∧ ((z = y ∧ x ∈ l₁) ∨ (z = x ∧ y ∈ l₁))
  | [], _, _, hx, _, _ => by simp at hx
  | c :: L, x, y, hx, hy, hne => by
    by_cases hcx : c = x
    · subst hcx
      have hy' : y ∈ L := by
        rcases List.mem_cons.mp hy with h | h
        · exact absurd h.symm hne
        · exact h
      obtain ⟨a, b, hab, hna⟩ := List.eq_append_cons_of_mem hy'
      refine ⟨c :: a, y, b, by simp [hab], ?_, Or.inl ⟨rfl, by simp⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun hh => hne hh.symm, hna⟩
    · by_cases hcy : c = y
      · subst hcy
        have hx' : x ∈ L := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h.symm hcx
          · exact h
        obtain ⟨a, b, hab, hna⟩ := List.eq_append_cons_of_mem hx'
        refine ⟨c :: a, x, b, by simp [hab], ?_, Or.inr ⟨rfl, by simp⟩⟩
        simp only [List.mem_cons, not_or]
        exact ⟨hne, hna⟩
      · have hx' : x ∈ L := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h.symm hcx
          · exact h
        have hy' : y ∈ L := by
          rcases List.mem_cons.mp hy with h | h
          · exact absurd h.symm hcy
          · exact h
        obtain ⟨l₁, z, l₂, hL, hz, hcase⟩ := first_occurrence_split L x y hx' hy' hne
        refine ⟨c :: l₁, z, l₂, by simp [hL], ?_, ?_⟩
        · simp only [List.mem_cons, not_or]
          refine ⟨?_, hz⟩
          rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact fun hh => hcy hh.symm
          · exact fun hh => hcx hh.symm
        · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, by simp [h2]⟩
          · exact Or.inr ⟨h1, by simp [h2]⟩

/-- A collision among the queried points makes the run bad (for any `ment`). -/
theorem collision_imp_Bad (ment : X → List D) (f : X → D) (t : OTree X D α)
    (hcol : ∃ x ∈ t.queried f, ∃ y ∈ t.queried f, x ≠ y ∧ f x = f y) : Bad ment f t [] := by
  obtain ⟨x, hx, y, hy, hne, hf⟩ := hcol
  obtain ⟨l₁, z, l₂, hL, hz, hcase⟩ := first_occurrence_split _ x y hx hy hne
  refine natBad_imp_Bad ment f t [] l₁ l₂ z (agree_nil f) hL (by simp) hz (Or.inl ?_)
  rcases hcase with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact ⟨x, Or.inr h2, hf.symm⟩
  · exact ⟨y, Or.inr h2, hf⟩

/-- **Birthday bound for an adaptive querier.**  A uniformly random `f : X → D` and an adaptive
algorithm with at most `q` queries: the number of `f` for which two DISTINCT queried points have the
same image satisfies `2 |D| #coll + q #F ≤ q² #F`, i.e. `Pr[collision] ≤ q (q - 1) / (2 |D|)`. -/
theorem collision_count (t : OTree X D α) (q : ℕ) (hd : t.DepthLE q) :
    2 * ((univ.filter (fun f : X → D =>
        ∃ x ∈ t.queried f, ∃ y ∈ t.queried f, x ≠ y ∧ f x = f y)).card * Fintype.card D)
        + q * Fintype.card (X → D)
      ≤ q * q * Fintype.card (X → D) := by
  have h := bad_count_nil (fun _ : X => ([] : List D)) 0 (by simp) t q hd
  have hsub : (univ.filter (fun f : X → D =>
        ∃ x ∈ t.queried f, ∃ y ∈ t.queried f, x ≠ y ∧ f x = f y)).card
      ≤ (univ.filter (fun f : X → D => Bad (fun _ : X => ([] : List D)) f t [])).card :=
    Finset.card_le_card fun f hf => by
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      exact collision_imp_Bad _ f t hf
  simp only [add_zero, one_mul, mul_zero, zero_mul] at h
  nlinarith [Nat.mul_le_mul_right (Fintype.card D) hsub]

/-- **A fixed point hits a fixed digest with probability exactly `1 / |D|`.** -/
theorem fixed_point_hit (x : X) (d : D) :
    (univ.filter (fun f : X → D => f x = d)).card * Fintype.card D = Fintype.card (X → D) := by
  have h := card_class_mul ([] : Hist X D) x (by simp) d
  simpa [agree_cons, agree_nil] using h

/-- The guessing event relative to a history: the algorithm outputs a pair `(x, d)` with `x` never
queried (not in the history, not queried later) and `f x = d`. -/
def Guess (f : X → D) : OTree X D (X × D) → Hist X D → Prop
  | .done a, h => a.1 ∉ h.map Prod.fst ∧ f a.1 = a.2
  | .query r k, h =>
    if r ∈ h.map Prod.fst then Guess f (k (f r)) h else Guess f (k (f r)) ((r, f r) :: h)

theorem guess_count_hist :
    ∀ (t : OTree X D (X × D)) (h : Hist X D),
      (univ.filter (fun f : X → D => Agree h f ∧ Guess f t h)).card * Fintype.card D
        ≤ (univ.filter (fun f : X → D => Agree h f)).card := by
  intro t
  induction t with
  | done a =>
    intro h
    by_cases ha : a.1 ∈ h.map Prod.fst
    · simp [Guess, ha]
    · rw [← card_class_mul h a.1 ha a.2]
      refine Nat.mul_le_mul_right _ (Finset.card_le_card fun f hf => ?_)
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      exact (agree_cons h a.1 a.2 f).mpr ⟨hf.2.2, hf.1⟩
  | query r k ih =>
    intro h
    by_cases hr : r ∈ h.map Prod.fst
    · obtain ⟨⟨r', d₀⟩, he, rfl⟩ := List.mem_map.mp hr
      have hcongr : univ.filter (fun f : X → D => Agree h f ∧ Guess f (.query r' k) h)
          = univ.filter (fun f : X → D => Agree h f ∧ Guess f (k d₀) h) := by
        refine Finset.filter_congr fun f _ => ?_
        constructor
        · rintro ⟨hA, hB⟩
          have hf : f r' = d₀ := hA _ he
          simp only [Guess, hr, ite_true, hf] at hB
          exact ⟨hA, hB⟩
        · rintro ⟨hA, hB⟩
          have hf : f r' = d₀ := hA _ he
          refine ⟨hA, ?_⟩
          simp only [Guess, hr, ite_true, hf]
          exact hB
      rw [hcongr]
      exact ih d₀ h
    · rw [card_split h r, Finset.sum_mul]
      have h1 := card_split h r (fun _ => True)
      simp only [and_true] at h1
      rw [h1]
      refine Finset.sum_le_sum fun d _ => ?_
      refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun f hf => ?_))
        (ih d ((r, d) :: h))
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      obtain ⟨hA, hB⟩ := hf
      have hf : f r = d := ((agree_cons h r d f).mp hA).1
      simp only [Guess, hr, ite_false, hf] at hB
      exact ⟨hA, hB⟩

theorem guess_of_unqueried (f : X → D) :
    ∀ (t : OTree X D (X × D)) (h : Hist X D), (t.run f).1 ∉ h.map Prod.fst →
      (t.run f).1 ∉ t.queried f → f (t.run f).1 = (t.run f).2 → Guess f t h := by
  intro t
  induction t with
  | done a => intro h h1 _ h3; exact ⟨h1, h3⟩
  | query r k ih =>
    intro h h1 h2 h3
    simp only [OTree.run, OTree.queried, List.mem_cons, not_or] at h1 h2 h3
    by_cases hr : r ∈ h.map Prod.fst
    · simp only [Guess, hr, ite_true]
      exact ih (f r) h h1 h2.2 h3
    · simp only [Guess, hr, ite_false]
      refine ih (f r) _ ?_ h2.2 h3
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨h2.1, h1⟩

/-- **Guessing an unqueried point, adaptively.**  Whatever the number of queries: the algorithm's
output `(x, d)` satisfies "`x` was never queried and `f x = d`" with probability at most `1 / |D|`. -/
theorem guess_count (t : OTree X D (X × D)) :
    (univ.filter (fun f : X → D =>
        (t.run f).1 ∉ t.queried f ∧ f (t.run f).1 = (t.run f).2)).card * Fintype.card D
      ≤ Fintype.card (X → D) := by
  have h := guess_count_hist t ([] : Hist X D)
  simp only [agree_nil, true_and, filter_true, card_univ] at h
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun f hf => ?_)) h
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact guess_of_unqueried f t [] (by simp) hf.1 hf.2

end Counting

/-! ## 5. Composition and arithmetic -/

section Composition

open Finset
open scoped Classical

/-- **Union composition, counting form.**  On a finite space of coins `Ω`: if every accepting run is a
bad run or an extracted win (`hRed`), bad runs have fraction at most `b / B` (`hBad`) and extracted
wins have fraction at most `e / E` (`hWin`), then accepting runs have fraction at most
`b / B + e / E`. -/
theorem compose_count {Ω : Type*} [Fintype Ω] (Acc BadEv Win : Ω → Prop)
    (hRed : ∀ ω, Acc ω → BadEv ω ∨ Win ω) (b B e E : ℕ)
    (hBad : (univ.filter BadEv).card * B ≤ b * Fintype.card Ω)
    (hWin : (univ.filter Win).card * E ≤ e * Fintype.card Ω) :
    (univ.filter Acc).card * (B * E) ≤ (b * E + e * B) * Fintype.card Ω := by
  have hsub : univ.filter Acc ⊆ univ.filter BadEv ∪ univ.filter Win := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    exact hRed ω hω
  have hcard : (univ.filter Acc).card ≤ (univ.filter BadEv).card + (univ.filter Win).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (univ.filter Acc).card * (B * E)
      ≤ ((univ.filter BadEv).card + (univ.filter Win).card) * (B * E) :=
        Nat.mul_le_mul_right _ hcard
    _ = (univ.filter BadEv).card * B * E + (univ.filter Win).card * E * B := by ring
    _ ≤ b * Fintype.card Ω * E + e * Fintype.card Ω * B :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hBad) (Nat.mul_le_mul_right _ hWin)
    _ = (b * E + e * B) * Fintype.card Ω := by ring

/-- **Soundness composition in the random-oracle model, with the extraction-failure term discharged
by `bad_count`.**  Coins: one uniformly random function `f : X → D` (all hash roles, transcript
included, are restrictions of it).  `t` is the combined experiment (prover, then verifier) as an
adaptive algorithm with at most `q` oracle queries.

Named hypotheses:
* `hment`: at most `m` digests are mentioned by one oracle input;
* `hRed` (REDUCTION, paper): every oracle for which the experiment accepts a false statement is one
  for which the run is `Bad`, or one for which the extracted strategy wins the underlying
  (salt-independent) information-theoretic game;
* `hWin` (IOP SOUNDNESS, assumed): that game is won for at most a fraction `e / E` of the oracles.

Conclusion: `Pr[accept false] ≤ W m q 0 / |D| + e / E`,
with `2 W m q 0 = (1 + m) q (q - 1) + 2 m q` (`W_closed`). -/
theorem soundness_compose {X D α : Type*} [Fintype X] [DecidableEq X] [Fintype D] (ment : X → List D) (m : ℕ)
    (hment : ∀ x, (ment x).length ≤ m) (t : OTree X D α) (q : ℕ) (hd : t.DepthLE q)
    (AccFalse Win : (X → D) → Prop)
    (hRed : ∀ f, AccFalse f → Bad ment f t [] ∨ Win f) (e E : ℕ)
    (hWin : (univ.filter Win).card * E ≤ e * Fintype.card (X → D)) :
    (univ.filter AccFalse).card * (Fintype.card D * E)
      ≤ (W m q 0 * E + e * Fintype.card D) * Fintype.card (X → D) := by
  have hBad := bad_count ment m hment t q [] hd
  simp only [agree_nil, true_and, List.length_nil, filter_true, card_univ] at hBad
  exact compose_count AccFalse (fun f => Bad ment f t []) Win hRed _ _ e E hBad hWin

/-! ### Arithmetic of the loss -/

/-- With two mentioned digests per query (a Merkle node has two children; a transcript input is
charged with the at most two roots it absorbs): `W 2 q 0 ≤ 2 q²`. -/
theorem W_two_le (q : ℕ) : W 2 q 0 ≤ 2 * q * q := by
  have h := W_closed 2 q 0
  nlinarith [Nat.zero_le q, Nat.zero_le (q * q)]

/-- With no mentioned digest (pure birthday): `2 W 0 q 0 + q = q²`. -/
theorem W_zero (q : ℕ) : 2 * W 0 q 0 + q = q * q := by
  have h := W_closed 0 q 0
  simpa using h

/-- If the total number of oracle queries (prover and verifier) is at most `2^k`, the extraction
loss `W 2 q 0 / 2^256` is at most `2^(2k+1) / 2^256`. -/
theorem loss_le_pow (q k : ℕ) (hq : q ≤ 2 ^ k) : W 2 q 0 ≤ 2 ^ (2 * k + 1) := by
  have h1 := W_two_le q
  have h2 : q * q ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hq hq
  have h3 : (2 : ℕ) ^ (2 * k + 1) = 2 * (2 ^ k * 2 ^ k) := by ring
  rw [h3]
  nlinarith

/-- `q ≤ 2^64` queries: loss at most `2^-127` (digests of 256 bits). -/
theorem loss_64 (q : ℕ) (hq : q ≤ 2 ^ 64) : W 2 q 0 * 2 ^ 127 ≤ 2 ^ 256 := by
  have := loss_le_pow q 64 hq
  calc W 2 q 0 * 2 ^ 127 ≤ 2 ^ (2 * 64 + 1) * 2 ^ 127 := Nat.mul_le_mul_right _ this
    _ = 2 ^ 256 := by norm_num

/-- `q ≤ 2^96` queries: loss at most `2^-63`. -/
theorem loss_96 (q : ℕ) (hq : q ≤ 2 ^ 96) : W 2 q 0 * 2 ^ 63 ≤ 2 ^ 256 := by
  have := loss_le_pow q 96 hq
  calc W 2 q 0 * 2 ^ 63 ≤ 2 ^ (2 * 96 + 1) * 2 ^ 63 := Nat.mul_le_mul_right _ this
    _ = 2 ^ 256 := by norm_num

/-- `q ≤ 2^77` queries: loss at most `2^-101`. -/
theorem loss_77 (q : ℕ) (hq : q ≤ 2 ^ 77) : W 2 q 0 * 2 ^ 101 ≤ 2 ^ 256 := by
  have := loss_le_pow q 77 hq
  calc W 2 q 0 * 2 ^ 101 ≤ 2 ^ (2 * 77 + 1) * 2 ^ 101 := Nat.mul_le_mul_right _ this
    _ = 2 ^ 256 := by norm_num

/-- The birthday barrier: the bound is vacuous at `2^128` queries, salted or not
(`W 2 (2^128) 0 > 2^256`). -/
theorem loss_vacuous_128 : 2 ^ 256 < W 2 (2 ^ 128) 0 := by
  have h := W_closed 2 (2 ^ 128) 0
  have e : (2 : ℕ) ^ 256 = 2 ^ 128 * 2 ^ 128 := by norm_num
  rw [e]
  have ha : 0 < (2 : ℕ) ^ 128 := by positivity
  generalize (2 : ℕ) ^ 128 = a at h ha ⊢
  nlinarith [Nat.zero_le (a * a)]

/-- The verifier's Merkle hash evaluations for `n₀` level-0 and `n₁` level-1 queries in trees of
depths `d₀`, `d₁`, counted without multiproof sharing (one leaf hash and one node hash per level for
each query): at most `2^12` for the pinned query counts (38, 28) and (58, 33) and any depths up to 24.
The count is the same with and without the level-0 salt. -/
theorem verifier_hashes_le (n₀ n₁ d₀ d₁ : ℕ) (hn : (n₀ = 38 ∧ n₁ = 28) ∨ (n₀ = 58 ∧ n₁ = 33))
    (h₀ : d₀ ≤ 24) (h₁ : d₁ ≤ 24) : n₀ * (1 + d₀) + n₁ * (1 + d₁) ≤ 2 ^ 12 := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end Composition

/-! ## Non-vacuity -/

section Examples

/-- The hypotheses of `binding` are satisfiable and the extractor returns a genuine collision: with a
constant leaf hash, two different leaves open at the same position. -/
example :
    Accepts (fun _ : Bool => (0 : Fin 2)) (fun p : Fin 2 × Fin 2 => p.1) 0 true [(false, 1)] ∧
    Accepts (fun _ : Bool => (0 : Fin 2)) (fun p : Fin 2 × Fin 2 => p.1) 0 false [(false, 1)] ∧
    findColl (fun _ : Bool => (0 : Fin 2)) (fun p : Fin 2 × Fin 2 => p.1) true false
      [(false, 1)] [(false, 1)] = some (.inl (true, false)) := by
  refine ⟨rfl, rfl, rfl⟩

/-- A node collision is found when the leaf hash is injective. -/
example :
    findColl (fun b : Bool => if b then (1 : Fin 2) else 0) (fun _ : Fin 2 × Fin 2 => (0 : Fin 2))
      true false [(false, 1)] [(false, 1)] = some (.inr ((1, 1), (0, 1))) := by
  decide

/-- `binding_of_injective` is not vacuous: injective leaf and node hashes exist together with an
accepting opening (`D = ℕ`, Cantor pairing). -/
example : ∃ (hL : ℕ → ℕ) (hN : ℕ × ℕ → ℕ), Function.Injective hL ∧ Function.Injective hN ∧
    Accepts hL hN (hN (hL 5, 7)) 5 [(false, 7)] :=
  ⟨id, fun p => Nat.pair p.1 p.2, Function.injective_id,
    fun a b h => by
      have := Nat.pair_eq_pair.mp h
      exact Prod.ext this.1 this.2, rfl⟩

/-- The second alternative of `position_swap` occurs without any collision: a node with two equal
children accepts the same opening at both positions. -/
example : climb (fun p : ℕ × ℕ => Nat.pair p.1 p.2) 3 [(false, 3)]
    = climb (fun p : ℕ × ℕ => Nat.pair p.1 p.2) 3 [(true, 3)] := rfl

/-- The hypotheses of `pt_compat_or_coll` / `two_tree_binding` are satisfiable: injective encodings
with disjoint ranges exist (tags). -/
example : ∃ (encL : ℕ → Bool × ℕ) (encN : ℕ × ℕ → Bool × ℕ), Function.Injective encL ∧
    Function.Injective encN ∧ ∀ l n, encL l ≠ encN n :=
  ⟨fun l => (false, l), fun p => (true, Nat.pair p.1 p.2),
    fun a b h => by simpa using h,
    fun a b h => by
      have h2 := (Prod.ext_iff.mp h).2
      have := Nat.pair_eq_pair.mp h2
      exact Prod.ext this.1 this.2,
    fun l n h => by simp at h⟩

/-- `collision_count` is attained: `X = D = Bool`, the algorithm queries both points (`q = 2`); the
bound reads `2 * (#coll * 2) + 2 * 4 ≤ 2 * 2 * 4`, i.e. `#coll ≤ 2`, and exactly the two constant
functions collide.  Here we only record that the depth hypothesis holds for this algorithm. -/
example : (OTree.query true (fun _ => OTree.query false (fun _ => OTree.done ()))
    : OTree Bool Bool Unit).DepthLE 2 := by
  intro d d'
  trivial

/-- `Bad` is not always true and not always false: for the one-query algorithm with a self-mentioning
input, the run is bad exactly when the answer equals the mentioned digest. -/
example : Bad (fun _ : Unit => [true]) (fun _ => true)
      (OTree.query () (fun _ => OTree.done ()) : OTree Unit Bool Unit) [] ∧
    ¬ Bad (fun _ : Unit => [true]) (fun _ => false)
      (OTree.query () (fun _ => OTree.done ()) : OTree Unit Bool Unit) [] := by
  constructor
  · simp [Bad, forb]
  · simp [Bad, forb]

open scoped Classical in
/-- `collision_count` instantiated on that algorithm: at most `2` of the `4` functions `Bool → Bool`
have `f true = f false` on the queried points (and exactly `2` do: the bound is attained). -/
example : (@Finset.filter _ (fun f : Bool → Bool =>
      ∃ x ∈ (OTree.query true (fun _ => OTree.query false (fun _ => OTree.done ()))
          : OTree Bool Bool Unit).queried f,
        ∃ y ∈ (OTree.query true (fun _ => OTree.query false (fun _ => OTree.done ()))
          : OTree Bool Bool Unit).queried f, x ≠ y ∧ f x = f y) (Classical.decPred _)
      Finset.univ).card ≤ 2 := by
  have h := collision_count (X := Bool) (D := Bool)
    (OTree.query true (fun _ => OTree.query false (fun _ => OTree.done ())) : OTree Bool Bool Unit)
    2 (by intro d d'; trivial)
  simp only [Fintype.card_bool, Fintype.card_pi, Finset.prod_const, Finset.card_univ] at h
  have key : ∀ n : ℕ, 2 * (n * 2) + 2 * 2 ^ 2 ≤ 2 * 2 * 2 ^ 2 → n ≤ 2 := fun n hn => by omega
  apply key
  convert h

open scoped Classical in
/-- The hypotheses of `soundness_compose` are satisfiable with a non-trivial conclusion: take the bad
event itself as the accepting event and an impossible game. -/
example : (Finset.univ.filter (fun f : Unit → Bool => Bad (fun _ : Unit => [true]) f
      (OTree.query () (fun _ => OTree.done ()) : OTree Unit Bool Unit) [])).card * (2 * 1)
    ≤ (W 1 1 0 * 1 + 0 * 2) * Fintype.card (Unit → Bool) := by
  have h := soundness_compose (X := Unit) (D := Bool) (fun _ : Unit => [true]) 1 (by simp)
    (OTree.query () (fun _ => OTree.done ()) : OTree Unit Bool Unit) 1 (by intro d; trivial)
    (fun f => Bad (fun _ : Unit => [true]) f
      (OTree.query () (fun _ => OTree.done ()) : OTree Unit Bool Unit) [])
    (fun _ => False) (fun f hf => Or.inl hf) 0 1 (by simp)
  simpa using h

/-- The value of the weight: `W 2 3 0 = 2 + 5 + 8`. -/
example : W 2 3 0 = 15 := by decide

end Examples

end UnsaltSound
end HinokiZK

