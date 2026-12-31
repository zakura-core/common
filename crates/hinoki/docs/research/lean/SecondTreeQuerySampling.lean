import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Ideal sampling law for BEEP query positions

The Rust loop masks field blocks down to position bits and rejects indices
already in its set. These are counting statements for fresh uniform input
blocks. They make the required input law explicit.
-/

namespace Hinoki.SecondTreeHiding

/-- Casting to a machine word before masking preserves the query index
when the queried domain fits the machine word. -/
theorem queryPositionMask (word width log : ℕ) (fits : log ≤ width) :
    (word % 2 ^ width) &&& (2 ^ log - 1) = word % 2 ^ log := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd word]
  exact pow_dvd_pow 2 fits

/-- Low bits of a uniform word, with enough high bits to fill the word. -/
def lowPosition (log extra : ℕ) (raw : Fin (2 ^ (log + extra))) : Fin (2 ^ log) :=
  ⟨raw.val % 2 ^ log, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private def splitWord (log extra : ℕ) :
    Fin (2 ^ (log + extra)) ≃ Fin (2 ^ log) × Fin (2 ^ extra) := by
  let width := 2 ^ log
  have positive : 0 < width := Nat.two_pow_pos _
  let high (raw : Fin (2 ^ (log + extra))) : Fin (2 ^ extra) :=
    ⟨raw.val / width, by
      apply (Nat.div_lt_iff_lt_mul positive).mpr
      simpa only [width, pow_add, Nat.mul_comm] using raw.isLt⟩
  let join (pos : Fin (2 ^ log)) (upper : Fin (2 ^ extra)) : Fin (2 ^ (log + extra)) :=
    ⟨width * upper.val + pos.val, by
      rw [pow_add]
      have small : pos.val < width := pos.isLt
      calc
        _ < width * (upper.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ upper.isLt⟩
  refine ⟨fun raw => (lowPosition log extra raw, high raw),
    fun p => join p.1 p.2, ?_, ?_⟩
  · intro raw
    apply Fin.ext
    exact Nat.div_add_mod raw.val width
  · rintro ⟨pos, upper⟩
    have small : pos.val < width := pos.isLt
    apply Prod.ext <;> apply Fin.ext
    · change (width * upper.val + pos.val) % width = pos.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt small]
    · change (width * upper.val + pos.val) / width = upper.val
      rw [Nat.mul_add_div positive, Nat.div_eq_of_lt small, Nat.add_zero]

/-- Every position has the same number of raw field words above it. -/
theorem lowPositionCount (log extra : ℕ) (pos : Fin (2 ^ log)) :
    Nat.card {raw : Fin (2 ^ (log + extra)) // lowPosition log extra raw = pos} = 2 ^ extra := by
  let words := splitWord log extra
  let split :
      {raw : Fin (2 ^ (log + extra)) // lowPosition log extra raw = pos} ≃ Fin (2 ^ extra) :=
    { toFun := fun raw => (words raw.val).2
      invFun := fun upper => ⟨words.symm (pos, upper),
        congrArg Prod.fst (words.apply_symm_apply (pos, upper))⟩
      left_inv := by
        intro raw
        apply Subtype.ext
        change words.symm (pos, (words raw.val).2) = raw.val
        apply words.injective
        rw [words.apply_symm_apply]
        exact Prod.ext raw.property.symm rfl
      right_inv := fun upper => congrArg Prod.snd (words.apply_symm_apply (pos, upper)) }
  rw [Nat.card_congr split, Nat.card_fin]

section RejectSeen

variable {A : Type*} [DecidableEq A]

/-- The first draw accepted by the duplicate rejection loop. -/
def firstUnseen (seen : Finset A) : List A → Option A
  | [] => none
  | first :: rest => if first ∈ seen then firstUnseen seen rest else some first

private theorem swapSeen (seen : Finset A) {a b : A} (ha : a ∉ seen) (hb : b ∉ seen)
    (x : A) : Equiv.swap a b x ∈ seen ↔ x ∈ seen := by
  by_cases xa : x = a
  · subst x
    simp [ha, hb]
  · by_cases xb : x = b
    · subst x
      simp [ha, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne xa xb]

/-- Renaming two unused positions commutes with duplicate rejection.
The same prefix of draws is discarded. -/
theorem firstUnseenSwap (seen : Finset A) {a b : A} (ha : a ∉ seen) (hb : b ∉ seen)
    (draws : List A) :
    firstUnseen seen (draws.map (Equiv.swap a b)) =
      (firstUnseen seen draws).map (Equiv.swap a b) := by
  induction draws with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, firstUnseen, swapSeen seen ha hb first]
    split_ifs
    · exact ih
    · rfl

/-- A cap on the number of draws has no preference between any two unseen
positions. The statement counts fixed-length tapes, with unused suffixes. -/
theorem acceptedPositionCount [Fintype A] (seen : Finset A) {a b : A}
    (ha : a ∉ seen) (hb : b ∉ seen) (cap : ℕ) :
    Nat.card {draws : Fin cap → A // firstUnseen seen (List.ofFn draws) = some a} =
      Nat.card {draws : Fin cap → A // firstUnseen seen (List.ofFn draws) = some b} := by
  let swapTape := fun (t : Fin cap → A) i => Equiv.swap a b (t i)
  have sends (t : Fin cap → A) :
      firstUnseen seen (List.ofFn (swapTape t)) =
        (firstUnseen seen (List.ofFn t)).map (Equiv.swap a b) := by
    change firstUnseen seen (List.ofFn ((Equiv.swap a b) ∘ t)) = _
    rw [← List.map_ofFn]
    exact firstUnseenSwap seen ha hb _
  let equiv :
      {draws : Fin cap → A // firstUnseen seen (List.ofFn draws) = some a} ≃
        {draws : Fin cap → A // firstUnseen seen (List.ofFn draws) = some b} :=
    { toFun := fun t => ⟨swapTape t.val, by rw [sends, t.property]; simp⟩
      invFun := fun t => ⟨swapTape t.val, by rw [sends, t.property]; simp⟩
      left_inv := fun t => Subtype.ext (funext fun i => Equiv.swap_apply_self _ _ _)
      right_inv := fun t => Subtype.ext (funext fun i => Equiv.swap_apply_self _ _ _) }
  exact Nat.card_congr equiv

private theorem exhausted (seen : Finset A) (draws : List A) :
    firstUnseen seen draws = none ↔ ∀ v ∈ draws, v ∈ seen := by
  induction draws with
  | nil => simp [firstUnseen]
  | cons first rest ih =>
    by_cases h : first ∈ seen <;> simp [firstUnseen, h, ih]

/-- A cap is exhausted precisely when every draw falls in the already
seen set. Under uniform independent draws its probability is
`(seen.card / Fintype.card A)^cap`. -/
theorem exhaustedPositionCount [Fintype A] (seen : Finset A) (cap : ℕ) :
    Nat.card {draws : Fin cap → A // firstUnseen seen (List.ofFn draws) = none} =
      seen.card ^ cap := by
  have all (draws : Fin cap → A) :
      firstUnseen seen (List.ofFn draws) = none ↔ ∀ i, draws i ∈ seen := by
    rw [exhausted]
    constructor
    · intro h i
      exact h (draws i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h v mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact h i
  let equiv : {draws : Fin cap → A // firstUnseen seen (List.ofFn draws) = none} ≃
      (Fin cap → ↥seen) :=
    { toFun := fun t i => ⟨t.val i, (all t.val).mp t.property i⟩
      invFun := fun t => ⟨fun i => (t i).val, (all _).mpr fun i => (t i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]

/-- The position loop on a finite word tape. Reaching the requested set
size returns immediately and leaves the unused suffix unconstrained. -/
def collectPositions (requested : ℕ) (seen : Finset A) : List A → Option (Finset A)
  | [] => if requested ≤ seen.card then some seen else none
  | draw :: rest =>
    if requested ≤ seen.card then some seen
    else collectPositions requested (insert draw seen) rest

theorem collectPositionsMap (e : Equiv.Perm A) (requested : ℕ)
    (seen : Finset A) (draws : List A) :
    collectPositions requested (seen.map e.toEmbedding) (draws.map e) =
      (collectPositions requested seen draws).map (Finset.map e.toEmbedding) := by
  induction draws generalizing seen with
  | nil =>
    simp only [List.map_nil, collectPositions, Finset.card_map]
    split_ifs <;> rfl
  | cons draw rest ih =>
    simp only [List.map_cons, collectPositions, Finset.card_map]
    split_ifs
    · rfl
    · change collectPositions requested (insert (e.toEmbedding draw) (seen.map e.toEmbedding))
        (rest.map e) = _
      rw [← Finset.map_insert]
      exact ih _

private theorem permMapsFinsets [Fintype A] (s t : Finset A) (equal : s.card = t.card) :
    ∃ e : Equiv.Perm A, s.map e.toEmbedding = t := by
  let inside : (s : Set A) ≃ (t : Set A) := Finset.equivOfCardEq equal
  let outside : ((s : Set A)ᶜ : Set A) ≃ ((t : Set A)ᶜ : Set A) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr inside])
  obtain ⟨e, agrees⟩ := (Equiv.Set.compl inside).symm outside
  refine ⟨e, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro w member
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp member
    change e v ∈ t
    rw [agrees ⟨v, hv⟩]
    exact (inside ⟨v, hv⟩).property
  · rw [Finset.card_map, equal]

/-- At any cap, every position set of the same size occurs on equally
many uniform position tapes. This is the law of the accepted set before
the Rust loop emits it in sorted order. -/
theorem acceptedSetCount [Fintype A] (requested cap : ℕ) (s t : Finset A)
    (equal : s.card = t.card) :
    Nat.card {draws : Fin cap → A // collectPositions requested ∅ (List.ofFn draws) = some s} =
    Nat.card {draws : Fin cap → A // collectPositions requested ∅ (List.ofFn draws) = some t} := by
  obtain ⟨e, sends⟩ := permMapsFinsets s t equal
  have back : t.map e.symm.toEmbedding = s := by
    rw [← sends]
    ext v
    simp
  have renamed (p : Equiv.Perm A) (draws : Fin cap → A) :
      collectPositions requested ∅ (List.ofFn (p ∘ draws)) =
        (collectPositions requested ∅ (List.ofFn draws)).map (Finset.map p.toEmbedding) := by
    rw [← List.map_ofFn, ← collectPositionsMap, Finset.map_empty]
  let same :
      {draws : Fin cap → A // collectPositions requested ∅ (List.ofFn draws) = some s} ≃
        {draws : Fin cap → A // collectPositions requested ∅ (List.ofFn draws) = some t} :=
    { toFun := fun a => ⟨e ∘ a.val, by rw [renamed, a.property, Option.map_some, sends]⟩
      invFun := fun b => ⟨e.symm ∘ b.val, by rw [renamed, b.property, Option.map_some, back]⟩
      left_inv := fun a => Subtype.ext (funext fun i => e.symm_apply_apply (a.val i))
      right_inv := fun b => Subtype.ext (funext fun i => e.apply_symm_apply (b.val i)) }
  exact Nat.card_congr same

end RejectSeen

/-- Every tape of low positions has an independent choice of high bits
for each draw. This count transports predicates on position tapes to
uniform raw word tapes. -/
theorem lowPositionTapeCount (log extra cap : ℕ) (P : (Fin cap → Fin (2 ^ log)) → Prop) :
    Nat.card {t : Fin cap → Fin (2 ^ (log + extra)) // P (lowPosition log extra ∘ t)} =
      Nat.card {t : Fin cap → Fin (2 ^ log) // P t} * (2 ^ extra) ^ cap := by
  let words := splitWord log extra
  let same : {t : Fin cap → Fin (2 ^ (log + extra)) // P (lowPosition log extra ∘ t)} ≃
      {t : Fin cap → Fin (2 ^ log) // P t} × (Fin cap → Fin (2 ^ extra)) :=
    { toFun := fun t => (⟨lowPosition log extra ∘ t.val, t.property⟩,
        fun i => (words (t.val i)).2)
      invFun := fun p => ⟨fun i => words.symm (p.1.val i, p.2 i), by
        have projected : (lowPosition log extra ∘
            fun i => words.symm (p.1.val i, p.2 i)) = p.1.val :=
          funext fun i => congrArg Prod.fst (words.apply_symm_apply (p.1.val i, p.2 i))
        rw [projected]
        exact p.1.property⟩
      left_inv := fun t => Subtype.ext (funext fun i => words.symm_apply_apply (t.val i))
      right_inv := fun p => Prod.ext
        (Subtype.ext (funext fun i => congrArg Prod.fst (words.apply_symm_apply _)))
        (funext fun i => congrArg Prod.snd (words.apply_symm_apply (p.1.val i, p.2 i))) }
  rw [Nat.card_congr same, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Uniform raw word tapes yield equal counts for any two equal-size
accepted query sets, with the same cap on both tapes. -/
theorem acceptedRawSetCount (log extra requested cap : ℕ) (s t : Finset (Fin (2 ^ log)))
    (equal : s.card = t.card) :
    Nat.card {raw : Fin cap → Fin (2 ^ (log + extra)) //
        collectPositions requested ∅ (List.ofFn (lowPosition log extra ∘ raw)) = some s} =
      Nat.card {raw : Fin cap → Fin (2 ^ (log + extra)) //
        collectPositions requested ∅ (List.ofFn (lowPosition log extra ∘ raw)) = some t} := by
  let accepted (set : Finset (Fin (2 ^ log))) (draws : Fin cap → Fin (2 ^ log)) :=
    collectPositions requested ∅ (List.ofFn draws) = some set
  change Nat.card {raw // accepted s (lowPosition log extra ∘ raw)} =
    Nat.card {raw // accepted t (lowPosition log extra ∘ raw)}
  rw [lowPositionTapeCount log extra cap (accepted s),
    lowPositionTapeCount log extra cap (accepted t), acceptedSetCount requested cap s t equal]

#print axioms queryPositionMask
#print axioms lowPositionCount
#print axioms firstUnseenSwap
#print axioms acceptedPositionCount
#print axioms exhaustedPositionCount
#print axioms collectPositionsMap
#print axioms acceptedSetCount
#print axioms lowPositionTapeCount
#print axioms acceptedRawSetCount

end Hinoki.SecondTreeHiding
