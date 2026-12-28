/-
# Rule P ("private reserve") of the compact-mask mixer: the matching theorem

Machine-checked part of Theorem P of `formal/notes/rs-mixer.md`, section 5.1.

The rule (NOT in the Rust code): in `Layout::visit` the candidate list of final lane `lam` is
`{pad in [1280, 3072) : pad mod 128 != lam}` instead of `{pad in [0, 3072) : ..}`.

Contents.

* Part 0 (`fyPick`, `candList`, `fyPick_candList_reserve`, `candList_length_P80`): an abstract
  model of the per-lane partial Fisher-Yates. Every selected pad is an element of the candidate
  list, hence `>= 1280` under the rule. The correspondence between `fyPick` and the Rust loop
  is by inspection, not machine-checked.
* Part 1 (`exists_minimal_violator`, `two_mul_card_biUnion_le`): Hall's theorem (Mathlib) gives,
  when no saturating matching exists, a violator `S` with `|N(S)| + 1 = |S|` in which every
  element of `N(S)` has two neighbours in `S`; hence `2 |N(S)| <= sum of the group sizes`.
* Part 2 (`lane_counts`, `lane_exact`, `lane_bound`): one final lane; exact count and the bound
  `(tau / CAND)^m` for a uniform injection.
* Part 3 (`bad_imp_viol`, `card_into_le`): the model (pad words, mixed words, mixed blocks, the
  class `Adm`), the deterministic core `2 tau <= 16 i + E`, and the product over the lanes.
* Part 4 (`theoremP`): the union bound. For every finite model,
  `#{mixers with some family of Adm without saturating matching} / #{mixers} <= pPriv`.
* Part 5 (`term_le_eps`, `pPriv_le_lead`, `lead_le_pPriv`, `pPriv_le_310/311/319`, `table_*`,
  `theoremP_P80_*`): for rule P_80 the sum `pPriv` is its leading term
  `C(8 NMB, 2) * 1792 / 1778^32` up to `113 (8 kmax + 1)(NMB + 1) / 2^400`.

What is NOT here: the real sampler (`u64 % remaining`, the factor `1 + 2^-36`), the reduction
from the rank statement to the matching (Lemma 1, Lemma 2, the requirement systems), and
everything about the rest of the opening. "Probability" is a ratio of cardinalities of finite
sets: the ideal law of the rule is the uniform law on `Mixer`.

Bridges to Hinoki that are paper only (`formal/notes/rulep.md` section 3; none is in Lean):

* (B1) that the patched `Layout::visit` realises a `Mixer` of this file (per final lane an injection
  of the lane's positions into the 1,778 candidates, uniform up to the sampler factor). Part 0
  proves only the range of the selected pads and the length of the lists; distinctness and
  uniformity of the outputs are hypotheses of the model (`Mixer` = injections, uniform law).
* (B2) that "not `Bad`" yields the hypothesis `RuleP.IsSatMatching` of `RuleP.eps_cv_le`. The two
  files use different types and no Lean lemma connects them.
* (B3) the real sampler (`u64 % remaining`) and the uniformity of the seed's stream.

The model has exactly 128 final lanes (`Lane = Fin 8 × Fin 16`); layouts with 256 final lanes are
outside the theorem. The bound is useful only while the number of groups stays below the lane
capacity; the numeric certificates stop at `NMB ≤ 896`, `kmax ≤ 96` and `NMB ≤ 487`, `kmax ≤ 128`.

No `sorry`, no `native_decide`, no new axioms; the numeric certificates use `decide +kernel`.
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

set_option linter.unusedSectionVars false

namespace HinokiZK
namespace PrivateReserve

open Finset


/-! ## Part 0: the selection is a selection from the candidate list -/

/-- Abstract `Layout::visit` for one final lane. -/
def fyPick {α : Type*} : List ℕ → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | d :: ds, a :: l =>
      ((a :: l).getD (d % (l.length + 1)) a) ::
        fyPick ds (((a :: l).set (d % (l.length + 1)) a).tail)

theorem getD_mem_of_mem {α : Type*} (L : List α) (j : ℕ) (a : α) (ha : a ∈ L) :
    L.getD j a ∈ L := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[j]? with
  | none => simpa using ha
  | some x => simpa using List.mem_of_getElem? h

/-- Every pad produced by the partial Fisher-Yates is an element of the candidate list. -/
theorem fyPick_subset {α : Type*} (ds : List ℕ) (L : List α) :
    ∀ x ∈ fyPick ds L, x ∈ L := by
  induction ds generalizing L with
  | nil => intro x hx; simp [fyPick] at hx
  | cons d ds ih =>
    cases L with
    | nil => intro x hx; simp [fyPick] at hx
    | cons a l =>
      intro x hx
      simp only [fyPick, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact getD_mem_of_mem _ _ _ (List.mem_cons_self)
      · have h1 := ih _ x hx
        have h2 := List.mem_of_mem_tail h1
        rcases List.mem_or_eq_of_mem_set h2 with h3 | h3
        · exact h3
        · rw [h3]; exact List.mem_cons_self

theorem fyPick_length_le {α : Type*} (ds : List ℕ) (L : List α) :
    (fyPick ds L).length ≤ ds.length := by
  induction ds generalizing L with
  | nil => simp [fyPick]
  | cons d ds ih =>
    cases L with
    | nil => simp [fyPick]
    | cons a l => simpa [fyPick] using ih _

/-- Candidate list of final lane `lane` under the rule with reserve bound `R`:
`(R..P).filter(|i| i % lanes != lane)`. `R = 0` is the stock rule. -/
def candList (R P lanes lane : ℕ) : List ℕ :=
  (List.range' R (P - R)).filter (fun p => p % lanes ≠ lane)

theorem mem_candList {R P lanes lane p : ℕ} (hRP : R ≤ P) :
    p ∈ candList R P lanes lane ↔ R ≤ p ∧ p < P ∧ p % lanes ≠ lane := by
  simp only [candList, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

/-- Under rule P no selected pad lies below the reserve bound. -/
theorem fyPick_candList_reserve {R P lanes lane : ℕ} (hRP : R ≤ P) (ds : List ℕ) :
    ∀ p ∈ fyPick ds (candList R P lanes lane), R ≤ p ∧ p < P ∧ p % lanes ≠ lane :=
  fun p hp => (mem_candList hRP).1 (fyPick_subset ds _ p hp)

/-! ## Part 1: Hall's theorem, minimal violator -/

theorem exists_minimal_violator {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (Gr : Finset ι) (N : ι → Finset α)
    (h : ¬ ∃ f : Gr → α, Function.Injective f ∧ ∀ g : Gr, f g ∈ N g) :
    ∃ S ⊆ Gr, S.Nonempty ∧ (S.biUnion N).card + 1 = S.card ∧
      ∀ t ∈ S.biUnion N, ∃ g₁ ∈ S, ∃ g₂ ∈ S, g₁ ≠ g₂ ∧ t ∈ N g₁ ∧ t ∈ N g₂ := by
  classical
  -- a violator exists
  have hv : ∃ S ∈ Gr.powerset.filter (fun S => (S.biUnion N).card < S.card), True := by
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective (fun g : Gr => N g)] at h
    push Not at h
    obtain ⟨s, hs⟩ := h
    refine ⟨s.map (Function.Embedding.subtype _), ?_, trivial⟩
    rw [mem_filter, mem_powerset]
    refine ⟨?_, ?_⟩
    · intro g hg
      rw [mem_map] at hg
      obtain ⟨x, _, rfl⟩ := hg
      exact x.2
    · have hb : (s.map (Function.Embedding.subtype _)).biUnion N =
          s.biUnion (fun g : Gr => N g) := by
        ext t; simp
      rw [card_map, hb]
      exact hs
  obtain ⟨S0, hS0, -⟩ := hv
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ (fun S : Finset ι => S.card) ⟨S0, hS0⟩
  rw [mem_filter, mem_powerset] at hS
  obtain ⟨hSG, hSv⟩ := hS
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  -- no proper subset is a violator
  have hsub : ∀ g ∈ S, (S.erase g).card ≤ ((S.erase g).biUnion N).card := by
    intro g hg
    by_contra hcon
    push Not at hcon
    have hmem : S.erase g ∈ Gr.powerset.filter (fun S => (S.biUnion N).card < S.card) := by
      rw [mem_filter, mem_powerset]
      exact ⟨(erase_subset _ _).trans hSG, hcon⟩
    have := hmin _ hmem
    rw [card_erase_of_mem hg] at this
    have := Finset.card_pos.2 ⟨g, hg⟩
    omega
  refine ⟨S, hSG, hne, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hne
    have h1 := hsub g hg
    have h2 : ((S.erase g).biUnion N).card ≤ (S.biUnion N).card :=
      card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
    rw [card_erase_of_mem hg] at h1
    omega
  · intro t ht
    obtain ⟨g₁, hg₁, ht₁⟩ := mem_biUnion.1 ht
    by_contra hcon
    push Not at hcon
    have h1 := hsub g₁ hg₁
    have h2 : (S.erase g₁).biUnion N ⊆ (S.biUnion N).erase t := by
      intro u hu
      obtain ⟨g₂, hg₂, hu₂⟩ := mem_biUnion.1 hu
      rw [mem_erase] at hg₂ ⊢
      refine ⟨?_, mem_biUnion.2 ⟨g₂, hg₂.2, hu₂⟩⟩
      rintro rfl
      exact hcon g₁ hg₁ g₂ hg₂.2 (Ne.symm hg₂.1) ht₁ hu₂
    have h3 := card_le_card h2
    rw [card_erase_of_mem ht] at h3
    rw [card_erase_of_mem hg₁] at h1
    have := Finset.card_pos.2 ⟨t, ht⟩
    omega

theorem two_mul_card_biUnion_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (N : ι → Finset α)
    (h2 : ∀ t ∈ S.biUnion N, ∃ g₁ ∈ S, ∃ g₂ ∈ S, g₁ ≠ g₂ ∧ t ∈ N g₁ ∧ t ∈ N g₂) :
    2 * (S.biUnion N).card ≤ ∑ g ∈ S, (N g).card := by
  classical
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := S.biUnion N) (fun g t => t ∈ N g)
  have hl : ∀ g ∈ S, ((S.biUnion N).bipartiteAbove (fun g t => t ∈ N g) g).card = (N g).card := by
    intro g hg
    congr 1
    ext t
    simp only [bipartiteAbove, mem_filter, mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨g, hg, h⟩, h⟩⟩
  rw [Finset.sum_congr rfl hl] at key
  rw [key]
  have hr : ∀ t ∈ S.biUnion N, 2 ≤ (S.bipartiteBelow (fun g t => t ∈ N g) t).card := by
    intro t ht
    obtain ⟨g₁, hg₁, g₂, hg₂, hne, ht₁, ht₂⟩ := h2 t ht
    have : 1 < (S.bipartiteBelow (fun g t => t ∈ N g) t).card := by
      rw [Finset.one_lt_card]
      exact ⟨g₁, by simp [bipartiteBelow, hg₁, ht₁], g₂, by simp [bipartiteBelow, hg₂, ht₂], hne⟩
    exact this
  calc 2 * (S.biUnion N).card = ∑ _t ∈ S.biUnion N, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum hr



/-! ## Part 2: one final lane -/

theorem descFactorial_mul_pow_le {t N : ℕ} (htN : t ≤ N) (m : ℕ) :
    t.descFactorial m * N ^ m ≤ t ^ m * N.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (t - m) * N ≤ t * (N - m) := by
      rcases le_or_gt m t with h | h
      · have e1 : (t - m) * N = t * N - m * N := Nat.sub_mul _ _ _
        have e2 : t * (N - m) = t * N - t * m := Nat.mul_sub _ _ _
        have e3 : t * m ≤ m * N := by rw [mul_comm]; exact Nat.mul_le_mul_left _ htN
        omega
      · simp [Nat.sub_eq_zero_of_le h.le]
    calc t.descFactorial (m + 1) * N ^ (m + 1)
        = ((t - m) * N) * (t.descFactorial m * N ^ m) := by
          rw [Nat.descFactorial_succ, pow_succ]; ring
      _ ≤ (t * (N - m)) * (t ^ m * N.descFactorial m) := Nat.mul_le_mul h1 ih
      _ = t ^ (m + 1) * N.descFactorial (m + 1) := by
          rw [Nat.descFactorial_succ, pow_succ]; ring

/-- The splitting of an injection `β ↪ α` into its restriction to `A` and the rest. -/
noncomputable def splitEmb {α β : Type*} [DecidableEq β] (A : Finset β) :
    (β ↪ α) ≃ Σ g : ({b // b ∈ A} ↪ α), ({b // ¬ b ∈ A} ↪ ↥(Set.range g)ᶜ) :=
  (Equiv.embeddingCongr (Equiv.sumCompl (fun b => b ∈ A)).symm (Equiv.refl α)).trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

theorem splitEmb_fst_apply {α β : Type*} [DecidableEq β] (A : Finset β) (f : β ↪ α) (p : {b // b ∈ A}) :
    (splitEmb A f).1 p = f p.1 := rfl

theorem card_split_fiber {α β : Type*} [Fintype α] [Fintype β] (A : Finset β)
    (g : {b // b ∈ A} ↪ α) :
    Nat.card ({b // ¬ b ∈ A} ↪ ↥(Set.range g)ᶜ) =
      (Fintype.card α - A.card).descFactorial (Fintype.card β - A.card) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_compl_set,
    Set.card_range_of_injective g.injective]
  simp [Fintype.card_subtype_compl]

/-- Exact counts for one final lane. With `N` candidates, `m = |A|` constrained positions and
`t = |T'|`: the injections `β ↪ α` number `N^(m↓) · c` and those mapping `A` into `T'` number
`t^(m↓) · c`, for the same `c` (`x^(m↓)` the falling factorial). -/
theorem lane_counts {α β : Type*} [Fintype α] [Fintype β] (A : Finset β) (T' : Finset α) :
    Nat.card (β ↪ α) = (Fintype.card α).descFactorial A.card *
        (Fintype.card α - A.card).descFactorial (Fintype.card β - A.card) ∧
      Nat.card {f : β ↪ α // ∀ b ∈ A, f b ∈ T'} = T'.card.descFactorial A.card *
        (Fintype.card α - A.card).descFactorial (Fintype.card β - A.card) := by
  classical
  constructor
  · rw [Nat.card_congr (splitEmb A), Nat.card_sigma]
    simp only [card_split_fiber]
    rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq]
    simp
  · have e1 : {f : β ↪ α // ∀ b ∈ A, f b ∈ T'} ≃
        {s : Σ g : ({b // b ∈ A} ↪ α), ({b // ¬ b ∈ A} ↪ ↥(Set.range g)ᶜ) //
          ∀ p, s.1 p ∈ T'} :=
      Equiv.subtypeEquiv (splitEmb A) (by
        intro f
        constructor
        · intro h p; exact h p.1 p.2
        · intro h b hb; exact h ⟨b, hb⟩)
    have e2 := Equiv.subtypeSigmaEquiv
      (fun g : ({b // b ∈ A} ↪ α) => ({b // ¬ b ∈ A} ↪ ↥(Set.range g)ᶜ))
      (fun g => ∀ p, g p ∈ T')
    rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
    simp only [card_split_fiber]
    have e3 : {g : {b // b ∈ A} ↪ α // ∀ p, g p ∈ T'} ≃ ({b // b ∈ A} ↪ {a // a ∈ T'}) :=
      Equiv.codRestrict _ (T' : Set α)
    rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr e3,
      Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
    simp

/-- One final lane, exact law: for a uniform injection of the positions into the `N` candidates,
`Pr[A ↦ T'] = t^(m↓) / N^(m↓) = ∏_{c<m} (t - c)/(N - c)` (cross-multiplied). -/
theorem lane_exact {α β : Type*} [Fintype α] [Fintype β] (A : Finset β) (T' : Finset α) :
    Nat.card {f : β ↪ α // ∀ b ∈ A, f b ∈ T'} * (Fintype.card α).descFactorial A.card =
      T'.card.descFactorial A.card * Nat.card (β ↪ α) := by
  obtain ⟨h1, h2⟩ := lane_counts A T'
  rw [h1, h2]; ring

/-- One final lane: among the injections of the positions `β` into the candidates `α`,
the number mapping all of `A` into `T'` is at most `(τ / CAND) ^ |A|` times the number of all
injections (stated without division). -/
theorem lane_bound {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset β) (T' : Finset α) (CAND τ : ℕ) (hc : CAND ≤ Fintype.card α)
    (hτ : T'.card ≤ τ) :
    Nat.card {f : β ↪ α // ∀ b ∈ A, f b ∈ T'} * CAND ^ A.card ≤
      τ ^ A.card * Nat.card (β ↪ α) := by
  obtain ⟨hall, hbad⟩ := lane_counts A T'
  set N := Fintype.card α with hN
  set m := A.card with hm
  set c := (N - m).descFactorial (Fintype.card β - m) with hcdef
  rw [hall, hbad]
  have htN : T'.card ≤ N := by rw [hN]; exact Finset.card_le_univ _
  have h1 := descFactorial_mul_pow_le htN m
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hC0 : CAND = 0 := by omega
    have hT0 : T'.card = 0 := by omega
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · simp [hC0, hT0, Nat.pos_iff_ne_zero.1 hmpos]
  · have hpos : 0 < N ^ m := pow_pos hNpos m
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc T'.card.descFactorial m * c * CAND ^ m * N ^ m
        = (T'.card.descFactorial m * N ^ m) * CAND ^ m * c := by ring
      _ ≤ (T'.card ^ m * N.descFactorial m) * CAND ^ m * c :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = (T'.card * CAND) ^ m * (N.descFactorial m * c) := by rw [mul_pow]; ring
      _ ≤ (τ * N) ^ m * (N.descFactorial m * c) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul hτ hc) m)
      _ = τ ^ m * (N.descFactorial m * c) * N ^ m := by rw [mul_pow]; ring



/-! ## Part 3: the model -/

section Model

/-- Selectable pads: 16 pads for each non-reserved pad word. -/
abbrev Pad (PW : Type*) := PW × Fin 16
/-- Final lanes: (word within the block, lane within the word). -/
abbrev Lane := Fin 8 × Fin 16
/-- Groups: a non-reserved pad word, a mixed word `(block, word in block)`, a mixed block. -/
abbrev Grp (PW B : Type*) := PW ⊕ ((B × Fin 8) ⊕ B)
/-- A mixer: for every final lane an injection of the blocks into that lane's candidates. -/
abbrev Mixer (B : Type*) {PW : Type*} (cand : Lane → Finset (Pad PW)) :=
  ∀ lam : Lane, B ↪ {p // p ∈ cand lam}

variable {PW B : Type*} [Fintype PW] [DecidableEq PW] [Fintype B] [DecidableEq B]
variable (cand : Lane → Finset (Pad PW))

/-- The pad of the mixed coordinate (block `b`, final lane `lam`). -/
def mixPad (ω : Mixer B cand) (b : B) (lam : Lane) : Pad PW := (ω lam b).1

/-- Neighbours of a group. -/
def nbr (ω : Mixer B cand) : Grp PW B → Finset (Pad PW)
  | .inl w => univ.image fun x : Fin 16 => (w, x)
  | .inr (.inl bv) => univ.image fun l : Fin 16 => mixPad cand ω bv.1 (bv.2, l)
  | .inr (.inr b) => univ.image fun lam : Lane => mixPad cand ω b lam

/-- The class `Adm`. -/
def Admissible (kmax : ℕ) (Gr : Finset (Grp PW B)) : Prop :=
  (∀ b v, Sum.inr (Sum.inl (b, v)) ∈ Gr → Sum.inr (Sum.inr b) ∉ Gr) ∧
  (univ.filter fun b : B => ∃ v : Fin 8, (Sum.inr (Sum.inl (b, v)) : Grp PW B) ∈ Gr).card ≤ kmax

/-- Some admissible family has no saturating matching. -/
def Bad (kmax : ℕ) (ω : Mixer B cand) : Prop :=
  ∃ Gr : Finset (Grp PW B), Admissible kmax Gr ∧
    ¬ ∃ f : Gr → Pad PW, Function.Injective f ∧ ∀ g : Gr, f g ∈ nbr cand ω g

/-- The mixed coordinates of the words `J` and the blocks `H`. -/
def coords (J : Finset (B × Fin 8)) (H : Finset B) : Finset (B × Lane) :=
  (J ×ˢ (univ : Finset (Fin 16))).image (fun p => (p.1.1, (p.1.2, p.2))) ∪
    H ×ˢ (univ : Finset Lane)

omit [Fintype B] in
theorem card_coords (J : Finset (B × Fin 8)) (H : Finset B)
    (hd : Disjoint H (J.image Prod.fst)) :
    (coords J H).card = 16 * J.card + 128 * H.card := by
  unfold coords
  rw [card_union_of_disjoint, card_image_of_injective, card_product, card_product]
  · simp [mul_comm]
  · rintro ⟨⟨b, v⟩, l⟩ ⟨⟨b', v'⟩, l'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_image] at hx
    obtain ⟨⟨⟨b, v⟩, l⟩, hp, rfl⟩ := hx
    rw [mem_product] at hp hx'
    exact Finset.disjoint_left.1 hd hx'.1 (mem_image.2 ⟨(b, v), hp.1, rfl⟩)

/-- The data of a violator, without the mixer. -/
def Viol (kmax : ℕ) (I : Finset PW) (J : Finset (B × Fin 8)) (H : Finset B)
    (T : Finset (Pad PW)) : Prop :=
  (J.image Prod.fst).card ≤ kmax ∧ Disjoint H (J.image Prod.fst) ∧
    I ×ˢ (univ : Finset (Fin 16)) ⊆ T ∧ T.card + 1 = I.card + J.card + H.card ∧
    2 * T.card ≤ 16 * I.card + 16 * J.card + 128 * H.card

instance (kmax : ℕ) (I : Finset PW) (J : Finset (B × Fin 8)) (H : Finset B)
    (T : Finset (Pad PW)) : Decidable (Viol kmax I J H T) := by unfold Viol; infer_instance

/-- All coordinates of `X` are mixed into `T`. -/
def Into (ω : Mixer B cand) (X : Finset (B × Lane)) (T : Finset (Pad PW)) : Prop :=
  ∀ x ∈ X, mixPad cand ω x.1 x.2 ∈ T

omit [Fintype PW] in
theorem card_nbr_le (ω : Mixer B cand) (g : Grp PW B) :
    (nbr cand ω g).card ≤ Sum.elim (fun _ => 16) (Sum.elim (fun _ => 16) (fun _ => 128)) g := by
  rcases g with w | bv | b
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)

/-- **Deterministic core of Theorem P.** -/
theorem bad_imp_viol (kmax : ℕ) (ω : Mixer B cand) (hbad : Bad cand kmax ω) :
    ∃ I J H T, Viol kmax I J H T ∧ Into cand ω (coords J H) T := by
  obtain ⟨Gr, ⟨hadm1, hadm2⟩, hno⟩ := hbad
  obtain ⟨S, hSG, -, hcard, htwo⟩ := exists_minimal_violator Gr (nbr cand ω) hno
  refine ⟨S.toLeft, S.toRight.toLeft, S.toRight.toRight, S.biUnion (nbr cand ω), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine le_trans (card_le_card ?_) hadm2
    intro b hb
    rw [mem_image] at hb
    obtain ⟨⟨b', v⟩, hbv, rfl⟩ := hb
    rw [mem_filter]
    exact ⟨mem_univ _, v, hSG (by simpa using hbv)⟩
  · rw [Finset.disjoint_left]
    intro b hb hb'
    rw [mem_image] at hb'
    obtain ⟨⟨b', v⟩, hbv, rfl⟩ := hb'
    exact hadm1 b' v (hSG (by simpa using hbv)) (hSG (by simpa using hb))
  · intro p hp
    rw [mem_product] at hp
    rw [mem_biUnion]
    exact ⟨Sum.inl p.1, by simpa using hp.1, by simp [nbr]⟩
  · rw [hcard, ← Finset.card_toLeft_add_card_toRight (u := S),
      ← Finset.card_toLeft_add_card_toRight (u := S.toRight)]
    ring
  · have h1 := two_mul_card_biUnion_le S (nbr cand ω) htwo
    have h2 : ∑ g ∈ S, (nbr cand ω g).card ≤
        ∑ g ∈ S, Sum.elim (fun _ => 16) (Sum.elim (fun _ => 16) (fun _ => 128)) g :=
      Finset.sum_le_sum fun g _ => card_nbr_le cand ω g
    have h3 : ∑ g ∈ S, Sum.elim (fun _ : PW => 16)
        (Sum.elim (fun _ : B × Fin 8 => 16) (fun _ : B => 128)) g =
        16 * S.toLeft.card + 16 * S.toRight.toLeft.card + 128 * S.toRight.toRight.card := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S)]
      rw [Finset.sum_disjSum]
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S.toRight)]
      rw [Finset.sum_disjSum]
      simp [mul_comm, add_assoc]
    omega
  · intro x hx
    unfold coords at hx
    rw [mem_union] at hx
    rw [mem_biUnion]
    rcases hx with hx | hx
    · rw [mem_image] at hx
      obtain ⟨⟨⟨b, v⟩, l⟩, hp, rfl⟩ := hx
      rw [mem_product] at hp
      exact ⟨Sum.inr (Sum.inl (b, v)), by simpa using hp.1, by simp [nbr]⟩
    · rw [mem_product] at hx
      exact ⟨Sum.inr (Sum.inr x.1), by simpa using hx.1, by simp [nbr]⟩

/-- **Probability step of Theorem P** (all lanes; counting form). -/
theorem card_into_le (CAND : ℕ) (hc : ∀ lam, CAND ≤ (cand lam).card)
    (X : Finset (B × Lane)) (T : Finset (Pad PW)) :
    Nat.card {ω : Mixer B cand // Into cand ω X T} * CAND ^ X.card ≤
      T.card ^ X.card * Nat.card (Mixer B cand) := by
  classical
  let Xl : Lane → Finset B := fun lam => univ.filter fun b => (b, lam) ∈ X
  let T' : ∀ lam : Lane, Finset {p // p ∈ cand lam} := fun lam => univ.filter fun p => p.1 ∈ T
  have hX : X.card = ∑ lam : Lane, (Xl lam).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    refine Finset.card_bij' (fun x _ => x.1) (fun b _ => (b, lam)) ?_ ?_ ?_ ?_
    · intro x hx; rw [mem_filter] at hx; simp only [Xl, mem_filter, mem_univ, true_and]
      rw [← hx.2]; exact hx.1
    · intro b hb; simp only [Xl, mem_filter, mem_univ, true_and] at hb; simp [hb]
    · intro x hx; rw [mem_filter] at hx; rw [← hx.2]
    · intro b _; rfl
  have e : {ω : Mixer B cand // Into cand ω X T} ≃
      ∀ lam : Lane, {f : B ↪ {p // p ∈ cand lam} // ∀ b ∈ Xl lam, f b ∈ T' lam} :=
    (Equiv.subtypeEquivRight (by
      intro ω
      simp only [Into, mixPad, Xl, T', mem_filter, mem_univ, true_and]
      constructor
      · intro h lam b hb; exact h (b, lam) hb
      · intro h x hx; exact h x.2 x.1 hx)).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, hX, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun lam _ => ?_
  refine lane_bound (Xl lam) (T' lam) CAND T.card ?_ ?_
  · rw [Fintype.card_coe]; exact hc lam
  · refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp; simpa [T'] using hp
    · intro p _ q _ h; exact Subtype.ext h

end Model



/-! ## Part 4: the union bound -/

section Union

/-- `min(1, (tau / CAND)^E)` with `tau = i + j + h - 1`, `E = 16 j + 128 h`. -/
def qTerm (CAND i j h : ℕ) : ℚ :=
  min 1 ((((i + j + h - 1 : ℕ) : ℚ) / CAND) ^ (16 * j + 128 * h))

/-- The index conditions of the sum `p_priv`. -/
def Valid (i j h : ℕ) : Prop :=
  1 ≤ i + j + h ∧ 16 * i ≤ i + j + h - 1 ∧ 2 * (i + j + h - 1) ≤ 16 * i + 16 * j + 128 * h

instance (i j h : ℕ) : Decidable (Valid i j h) := by unfold Valid; infer_instance

/-- Number of pad sets times the probability bound. `n` non-reserved pad words (`SP = 16 n`). -/
def fTerm (n CAND i j h : ℕ) : ℚ :=
  if Valid i j h then ((16 * n - 16 * i).choose (i + j + h - 1 - 16 * i) : ℚ) * qTerm CAND i j h
  else 0

/-- One term of `p_priv`. -/
def term (n NMB CAND i j h : ℕ) : ℚ :=
  (n.choose i : ℚ) * ((8 * NMB).choose j) * ((NMB - (j + 7) / 8).choose h) * fTerm n CAND i j h

/-- The sum `p_priv` of Theorem P (`n = 192 - rw`, `SP = 16 n`). -/
def pPriv (n NMB kmax CAND : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1), term n NMB CAND i j h

theorem qTerm_nonneg (CAND i j h : ℕ) : 0 ≤ qTerm CAND i j h := by
  unfold qTerm
  exact le_min zero_le_one (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

theorem fTerm_nonneg (n CAND i j h : ℕ) : 0 ≤ fTerm n CAND i j h := by
  unfold fTerm
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (qTerm_nonneg _ _ _ _)
  · exact le_rfl

theorem term_nonneg (n NMB CAND i j h : ℕ) : 0 ≤ term n NMB CAND i j h := by
  unfold term
  exact mul_nonneg (by positivity) (fTerm_nonneg _ _ _ _ _)

/-- Summing a function of the cardinality over all subsets. -/
theorem sum_finset_card {β : Type*} [Fintype β] [DecidableEq β] (f : ℕ → ℚ) :
    ∑ s : Finset β, f s.card =
      ∑ m ∈ range (Fintype.card β + 1), ((Fintype.card β).choose m : ℚ) * f m := by
  have h := Finset.sum_powerset_apply_card f (x := (univ : Finset β))
  rw [powerset_univ, card_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]

/-- The number of `τ`-sets containing a fixed set `A`. -/
theorem card_supersets_le {γ : Type*} [Fintype γ] [DecidableEq γ] (A : Finset γ) (τ : ℕ) :
    (univ.filter (fun T : Finset γ => A ⊆ T ∧ T.card = τ)).card ≤
      (Fintype.card γ - A.card).choose (τ - A.card) := by
  have h : (univ.filter (fun T : Finset γ => A ⊆ T ∧ T.card = τ)).card ≤
      (powersetCard (τ - A.card) (univ \ A)).card := by
    refine Finset.card_le_card_of_injOn (fun T => T \ A) ?_ ?_
    · intro T hT
      rw [mem_coe, mem_filter] at hT
      rw [mem_coe, mem_powersetCard]
      replace hT := hT.2
      refine ⟨sdiff_subset_sdiff (subset_univ _) (subset_refl _), ?_⟩
      rw [card_sdiff_of_subset hT.1, hT.2]
    · intro T hT T' hT' hTT
      rw [mem_coe, mem_filter] at hT hT'
      replace hT := hT.2
      replace hT' := hT'.2
      simp only at hTT
      rw [← sdiff_union_of_subset hT.1, ← sdiff_union_of_subset hT'.1, hTT]
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ] at h
  exact h

variable {PW B : Type*} [Fintype PW] [DecidableEq PW] [Fintype B] [DecidableEq B]
variable (cand : Lane → Finset (Pad PW))

/-- Probability bound for one violator datum. -/
theorem into_ratio_le (CAND : ℕ) (hC : 0 < CAND) (hc : ∀ lam, CAND ≤ (cand lam).card)
    (kmax : ℕ) (I : Finset PW) (J : Finset (B × Fin 8)) (H : Finset B) (T : Finset (Pad PW))
    (hv : Viol kmax I J H T) :
    (Nat.card {ω : Mixer B cand // Into cand ω (coords J H) T} : ℚ) / Nat.card (Mixer B cand) ≤
      qTerm CAND I.card J.card H.card := by
  obtain ⟨-, hd, -, hT, -⟩ := hv
  have h1 := card_into_le cand CAND hc (coords J H) T
  rw [card_coords J H hd] at h1
  have hτ : T.card = I.card + J.card + H.card - 1 := by omega
  rw [hτ] at h1
  have hle : Nat.card {ω : Mixer B cand // Into cand ω (coords J H) T} ≤
      Nat.card (Mixer B cand) := Finite.card_subtype_le _
  unfold qTerm
  rcases Nat.eq_zero_or_pos (Nat.card (Mixer B cand)) with h0 | hpos
  · have : Nat.card {ω : Mixer B cand // Into cand ω (coords J H) T} = 0 := by omega
    rw [this, h0]
    simp only [Nat.cast_zero, div_zero]
    exact le_min zero_le_one
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  · have hposQ : (0 : ℚ) < Nat.card (Mixer B cand) := by exact_mod_cast hpos
    have hCQ : (0 : ℚ) < CAND := by exact_mod_cast hC
    refine le_min ?_ ?_
    · rw [div_le_one hposQ]; exact_mod_cast hle
    · rw [div_pow, div_le_div_iff₀ hposQ (pow_pos hCQ _)]
      exact_mod_cast h1

/-- Union over the violator data. -/
theorem card_bad_le (kmax : ℕ) :
    Nat.card {ω : Mixer B cand // Bad cand kmax ω} ≤
      ∑ I : Finset PW, ∑ J : Finset (B × Fin 8), ∑ H : Finset B, ∑ T : Finset (Pad PW),
        if Viol kmax I J H T then Nat.card {ω : Mixer B cand // Into cand ω (coords J H) T}
        else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : (univ.filter fun ω : Mixer B cand => Bad cand kmax ω) ⊆
      (univ.filter fun q : Finset PW × Finset (B × Fin 8) × Finset B × Finset (Pad PW) =>
        Viol kmax q.1 q.2.1 q.2.2.1 q.2.2.2).biUnion
        (fun q => univ.filter fun ω : Mixer B cand => Into cand ω (coords q.2.1 q.2.2.1) q.2.2.2) := by
    intro ω hω
    rw [mem_filter] at hω
    obtain ⟨I, J, H, T, hv, hi⟩ := bad_imp_viol cand kmax ω hω.2
    rw [mem_biUnion]
    exact ⟨(I, J, H, T), by simpa using hv, by simpa using hi⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun H _ => ?_
  refine Finset.sum_le_sum fun T _ => ?_
  split_ifs
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · exact le_rfl

omit [Fintype B] in
theorem card_le_eight_mul_blocks (J : Finset (B × Fin 8)) :
    J.card ≤ 8 * (J.image Prod.fst).card := by
  have h : J ⊆ (J.image Prod.fst) ×ˢ (univ : Finset (Fin 8)) := by
    intro x hx
    rw [mem_product]
    exact ⟨mem_image_of_mem _ hx, mem_univ _⟩
  have := card_le_card h
  rw [card_product] at this
  simpa [mul_comm] using this

/-- Sum over the pad sets `T`. -/
theorem sum_T_le (CAND kmax : ℕ) (I : Finset PW) (J : Finset (B × Fin 8)) (H : Finset B) :
    (∑ T : Finset (Pad PW), if Viol kmax I J H T then qTerm CAND I.card J.card H.card else 0) ≤
      if (J.image Prod.fst).card ≤ kmax ∧ Disjoint H (J.image Prod.fst) then
        fTerm (Fintype.card PW) CAND I.card J.card H.card else 0 := by
  have hq := qTerm_nonneg CAND I.card J.card H.card
  by_cases hAD : (J.image Prod.fst).card ≤ kmax ∧ Disjoint H (J.image Prod.fst)
  swap
  · rw [ite_eq_right hAD]
    refine Finset.sum_nonpos fun T _ => ?_
    rw [ite_eq_right]
    intro hv; exact hAD ⟨hv.1, hv.2.1⟩
  rw [ite_eq_left hAD]
  have hown : (I ×ˢ (univ : Finset (Fin 16))).card = 16 * I.card := by
    rw [card_product]; simp [mul_comm]
  by_cases hval : Valid I.card J.card H.card
  swap
  · unfold fTerm
    rw [ite_eq_right hval]
    refine Finset.sum_nonpos fun T _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, -, hsub, hT, h2⟩
    have := card_le_card hsub
    rw [hown] at this
    exact hval ⟨by omega, by omega, by omega⟩
  unfold fTerm
  rw [ite_eq_left hval]
  calc (∑ T : Finset (Pad PW), if Viol kmax I J H T then qTerm CAND I.card J.card H.card else 0)
      ≤ ∑ T : Finset (Pad PW), if (I ×ˢ (univ : Finset (Fin 16)) ⊆ T ∧
          T.card = I.card + J.card + H.card - 1) then qTerm CAND I.card J.card H.card else 0 := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hv : Viol kmax I J H T
        · rw [ite_eq_left hv, ite_eq_left]
          obtain ⟨-, -, hsub, hT, -⟩ := hv
          exact ⟨hsub, by omega⟩
        · rw [ite_eq_right hv]; split_ifs
          · exact hq
          · exact le_rfl
    _ = ((univ.filter (fun T : Finset (Pad PW) => I ×ˢ (univ : Finset (Fin 16)) ⊆ T ∧
          T.card = I.card + J.card + H.card - 1)).card : ℚ) * qTerm CAND I.card J.card H.card := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        have := card_supersets_le (I ×ˢ (univ : Finset (Fin 16))) (I.card + J.card + H.card - 1)
        rw [hown] at this
        have hc : Fintype.card (Pad PW) = 16 * Fintype.card PW := by
          simp [Fintype.card_prod, mul_comm]
        rw [hc] at this
        exact_mod_cast this

/-- Sum over the block sets `H` avoiding the blocks `K`. -/
theorem sum_H_le (G : ℕ → ℚ) (hG : ∀ h, 0 ≤ G h) (K : Finset B) (m : ℕ) (hm : m ≤ K.card) :
    (∑ H : Finset B, if Disjoint H K then G H.card else 0) ≤
      ∑ h ∈ range (Fintype.card B + 1), ((Fintype.card B - m).choose h : ℚ) * G h := by
  have h1 : (∑ H : Finset B, if Disjoint H K then G H.card else 0) =
      ∑ H ∈ (univ \ K).powerset, G H.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    rw [Finset.subset_sdiff]
    simp
  rw [h1, Finset.sum_powerset_apply_card]
  have hcard : (univ \ K).card = Fintype.card B - K.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [hcard]
  calc ∑ h ∈ range (Fintype.card B - K.card + 1), (Fintype.card B - K.card).choose h • G h
      ≤ ∑ h ∈ range (Fintype.card B - K.card + 1), ((Fintype.card B - m).choose h : ℚ) * G h := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hG h)
        exact_mod_cast Nat.choose_le_choose h (by omega)
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro x hx; rw [mem_range] at hx ⊢; omega
        · intro h _ _; exact mul_nonneg (Nat.cast_nonneg _) (hG h)

/-- Sum over the word sets `J`. -/
theorem sum_J_le (G : ℕ → ℚ) (hG : ∀ j, 0 ≤ G j) (kmax : ℕ) :
    (∑ J : Finset (B × Fin 8), if (J.image Prod.fst).card ≤ kmax then G J.card else 0) ≤
      ∑ j ∈ range (8 * kmax + 1), ((8 * Fintype.card B).choose j : ℚ) * G j := by
  calc (∑ J : Finset (B × Fin 8), if (J.image Prod.fst).card ≤ kmax then G J.card else 0)
      ≤ ∑ J : Finset (B × Fin 8), (fun j => if j ≤ 8 * kmax then G j else 0) J.card := by
        refine Finset.sum_le_sum fun J _ => ?_
        have := card_le_eight_mul_blocks J
        by_cases h : (J.image Prod.fst).card ≤ kmax
        · rw [ite_eq_left h]; simp only; rw [ite_eq_left (by omega)]
        · rw [ite_eq_right h]; simp only; split_ifs
          · exact hG _
          · exact le_rfl
    _ = ∑ j ∈ range (8 * Fintype.card B + 1),
          ((8 * Fintype.card B).choose j : ℚ) * (if j ≤ 8 * kmax then G j else 0) := by
        rw [sum_finset_card (β := B × Fin 8) (fun j => if j ≤ 8 * kmax then G j else 0)]
        simp [Fintype.card_prod, mul_comm]
    _ = ∑ j ∈ (range (8 * Fintype.card B + 1)).filter (fun j => j ≤ 8 * kmax),
          ((8 * Fintype.card B).choose j : ℚ) * G j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro x hx; rw [mem_filter] at hx; rw [mem_range]; omega
        · intro j _ _; exact mul_nonneg (Nat.cast_nonneg _) (hG j)

/-- **Theorem P** (universal Hall property under the ideal law of rule P), counting form. -/
theorem theoremP (CAND : ℕ) (hC : 0 < CAND) (hc : ∀ lam, CAND ≤ (cand lam).card) (kmax : ℕ) :
    (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) / Nat.card (Mixer B cand) ≤
      pPriv (Fintype.card PW) (Fintype.card B) kmax CAND := by
  set N : ℚ := (Nat.card (Mixer B cand) : ℚ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- union bound
  have h1 : (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) / N ≤
      ∑ I : Finset PW, ∑ J : Finset (B × Fin 8), ∑ H : Finset B, ∑ T : Finset (Pad PW),
        if Viol kmax I J H T then qTerm CAND I.card J.card H.card else 0 := by
    have h := card_bad_le (B := B) cand kmax
    have hq : (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) ≤
        ∑ I : Finset PW, ∑ J : Finset (B × Fin 8), ∑ H : Finset B, ∑ T : Finset (Pad PW),
        if Viol kmax I J H T then
          (Nat.card {ω : Mixer B cand // Into cand ω (coords J H) T} : ℚ) else 0 := by
      exact_mod_cast h
    calc (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) / N
        ≤ (∑ I : Finset PW, ∑ J : Finset (B × Fin 8), ∑ H : Finset B, ∑ T : Finset (Pad PW),
          if Viol kmax I J H T then
            (Nat.card {ω : Mixer B cand // Into cand ω (coords J H) T} : ℚ) else 0) / N :=
          div_le_div_of_nonneg_right hq hN0
      _ ≤ _ := by
          simp only [Finset.sum_div]
          refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
            Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun T _ => ?_
          split_ifs with hv
          · exact into_ratio_le cand CAND hC hc kmax I J H T hv
          · simp
  refine h1.trans ?_
  -- regrouping by cardinalities
  set n := Fintype.card PW with hn
  set NMB := Fintype.card B with hNMB
  let G2 : ℕ → ℕ → ℚ := fun i j =>
    ∑ h ∈ range (NMB + 1), ((NMB - (j + 7) / 8).choose h : ℚ) * fTerm n CAND i j h
  have hG2 : ∀ i j, 0 ≤ G2 i j := fun i j =>
    Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) (fTerm_nonneg _ _ _ _ _)
  let G3 : ℕ → ℚ := fun i =>
    ∑ j ∈ range (8 * kmax + 1), ((8 * NMB).choose j : ℚ) * G2 i j
  have hI : ∀ I : Finset PW,
      (∑ J : Finset (B × Fin 8), ∑ H : Finset B, ∑ T : Finset (Pad PW),
        if Viol kmax I J H T then qTerm CAND I.card J.card H.card else 0) ≤ G3 I.card := by
    intro I
    calc (∑ J : Finset (B × Fin 8), ∑ H : Finset B, ∑ T : Finset (Pad PW),
          if Viol kmax I J H T then qTerm CAND I.card J.card H.card else 0)
        ≤ ∑ J : Finset (B × Fin 8), ∑ H : Finset B,
            if (J.image Prod.fst).card ≤ kmax ∧ Disjoint H (J.image Prod.fst) then
              fTerm n CAND I.card J.card H.card else 0 :=
          Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun H _ => sum_T_le CAND kmax I J H
      _ = ∑ J : Finset (B × Fin 8), if (J.image Prod.fst).card ≤ kmax then
            (∑ H : Finset B, if Disjoint H (J.image Prod.fst) then
              fTerm n CAND I.card J.card H.card else 0) else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases hA : (J.image Prod.fst).card ≤ kmax
          · simp [hA]
          · simp [hA]
      _ ≤ ∑ J : Finset (B × Fin 8), if (J.image Prod.fst).card ≤ kmax then
            G2 I.card J.card else 0 := by
          refine Finset.sum_le_sum fun J _ => ?_
          by_cases hA : (J.image Prod.fst).card ≤ kmax
          · rw [ite_eq_left hA, ite_eq_left hA]
            refine sum_H_le (fun h => fTerm n CAND I.card J.card h)
              (fun h => fTerm_nonneg _ _ _ _ _) (J.image Prod.fst) ((J.card + 7) / 8) ?_
            have := card_le_eight_mul_blocks J
            omega
          · rw [ite_eq_right hA, ite_eq_right hA]
      _ ≤ G3 I.card := sum_J_le (G2 I.card) (hG2 I.card) kmax
  refine (Finset.sum_le_sum fun I _ => hI I).trans ?_
  rw [sum_finset_card (β := PW) G3]
  unfold pPriv
  refine le_of_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [G3, G2, term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => ?_
  ring

end Union



/-! ## Part 5: numerics for rule P_80 -/

section Numerics

theorem choose_le_choose_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Generic closing step: a count `c ≤ P / D` times `(τ/CAND)^E`, with `e ≤ E`. -/
theorem closing (c τ E e P D CAND : ℕ) (hCAND : 0 < CAND) (hD : 0 < D) (hτ : τ ≤ CAND)
    (heE : e ≤ E) (hc : c * D ≤ P) (hchk : P * τ ^ e * 2 ^ 400 ≤ D * CAND ^ e) :
    (c : ℚ) * min 1 (((τ : ℚ) / CAND) ^ E) ≤ 1 / 2 ^ 400 := by
  have hCQ : (0 : ℚ) < CAND := by exact_mod_cast hCAND
  have hr0 : (0 : ℚ) ≤ (τ : ℚ) / CAND := div_nonneg (Nat.cast_nonneg _) hCQ.le
  have hr1 : (τ : ℚ) / CAND ≤ 1 := by rw [div_le_one hCQ]; exact_mod_cast hτ
  have h1 : min 1 (((τ : ℚ) / CAND) ^ E) ≤ ((τ : ℚ) / CAND) ^ e :=
    (min_le_right _ _).trans (pow_le_pow_of_le_one hr0 hr1 heE)
  have h2 : c * τ ^ e * 2 ^ 400 ≤ CAND ^ e := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc D * (c * τ ^ e * 2 ^ 400) = (c * D) * τ ^ e * 2 ^ 400 := by ring
      _ ≤ P * τ ^ e * 2 ^ 400 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ ≤ D * CAND ^ e := hchk
  calc (c : ℚ) * min 1 (((τ : ℚ) / CAND) ^ E) ≤ (c : ℚ) * ((τ : ℚ) / CAND) ^ e :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((c * τ ^ e : ℕ) : ℚ) / ((CAND ^ e : ℕ) : ℚ) := by push_cast; rw [div_pow]; ring
    _ ≤ 1 / 2 ^ 400 := by
        rw [div_le_div_iff₀ (by exact_mod_cast pow_pos hCAND e) (pow_pos (by norm_num) 400), one_mul]
        exact_mod_cast h2

/-- Exponent used for small `τ`. -/
def e1 (τ : ℕ) : ℕ := 16 * (τ + 1 - τ / 16)
/-- Exponent used for large `τ`. -/
def e2 (J0 τ : ℕ) : ℕ := 16 * (τ + 1 - τ / 16) + 112 * (τ + 1 - τ / 16 - J0)

/-- **Domination of every non-leading term** (rule P_80: `n = 112`, `SP = 1792`, `CAND = 1778`).
`NMB0, J0 = 8 kmax0` is a dominating parameter row; the three numeric hypotheses are checked by
the kernel for the two dominating rows below. -/
theorem term_le_eps (NMB0 J0 τmax kF : ℕ) (hW0 : 0 < NMB0) (hJ : J0 ≤ 8 * NMB0 / 2)
    (hF : 2 ^ kF ≤ Nat.factorial J0) (hτmax : τmax ≤ 1778)
    (hmax : ∀ τ i j h : ℕ, 16 * i ≤ τ → τ + 1 = i + j + h → j ≤ J0 → h + (j + 7) / 8 ≤ NMB0 →
      τ ≤ τmax)
    (hchk0 : (8 * NMB0) ^ 2 * 1792 * 1 ^ 144 * 2 ^ 400 ≤ 1 * 1778 ^ 144)
    (hchk1 : ∀ τ < 301, 2 ≤ τ →
      112 ^ (τ / 16) * (8 * NMB0) ^ (τ + 1) * 1792 ^ τ * τ ^ e1 τ * 2 ^ 400 ≤ 1778 ^ e1 τ)
    (hchk2 : ∀ τ < τmax + 1, 300 < τ →
      2 ^ (1904 + NMB0) * (8 * NMB0) ^ J0 * τ ^ e2 J0 τ * 2 ^ 400 ≤ 2 ^ kF * 1778 ^ e2 J0 τ)
    (NMB : ℕ) (hNMB : NMB ≤ NMB0) (i j h : ℕ) (hj : j ≤ J0) (hne : ¬ (i = 0 ∧ j = 2 ∧ h = 0)) :
    term 112 NMB 1778 i j h ≤ 1 / 2 ^ 400 := by
  have heps : (0 : ℚ) ≤ 1 / 2 ^ 400 := by positivity
  unfold term fTerm
  by_cases hval : Valid i j h
  swap
  · rw [ite_eq_right hval, mul_zero]; exact heps
  rw [ite_eq_left hval]
  obtain ⟨hv1, hv2, hv3⟩ := hval
  by_cases h1 : Nat.choose 112 i = 0
  · rw [h1]; simp only [Nat.cast_zero, zero_mul]; exact heps
  by_cases h2 : Nat.choose (8 * NMB) j = 0
  · rw [h2]; simp only [Nat.cast_zero, zero_mul, mul_zero]; exact heps
  by_cases h3 : Nat.choose (NMB - (j + 7) / 8) h = 0
  · rw [h3]; simp only [Nat.cast_zero, zero_mul, mul_zero]; exact heps
  rw [Nat.choose_eq_zero_iff, not_lt] at h1 h2 h3
  have hh : h + (j + 7) / 8 ≤ NMB0 := by omega
  set τ := i + j + h - 1 with hτdef
  have hτ1 : τ + 1 = i + j + h := by omega
  have hτle : τ ≤ τmax := hmax τ i j h hv2 hτ1 hj hh
  set c := Nat.choose 112 i * Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h *
    Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) with hcdef
  have hgoal : (Nat.choose 112 i : ℚ) * (Nat.choose (8 * NMB) j) *
      (Nat.choose (NMB - (j + 7) / 8) h) *
      ((Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) : ℚ) * qTerm 1778 i j h) =
      (c : ℚ) * min 1 (((τ : ℚ) / (1778 : ℕ)) ^ (16 * j + 128 * h)) := by
    rw [hcdef]; unfold qTerm; push_cast; ring
  rw [hgoal]
  have hW : 8 * NMB ≤ 8 * NMB0 := by omega
  have hWpos : 0 < 8 * NMB0 := by omega
  -- bounds on the four binomials
  have b1 : Nat.choose 112 i ≤ 112 ^ (τ / 16) :=
    (Nat.choose_le_pow 112 i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have b1' : Nat.choose 112 i ≤ 2 ^ 112 := Nat.choose_le_two_pow 112 i
  have b2 : Nat.choose (8 * NMB) j ≤ (8 * NMB0) ^ j :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hW j)
  have b3 : Nat.choose (NMB - (j + 7) / 8) h ≤ (8 * NMB0) ^ h :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) h)
  have b3' : Nat.choose (NMB - (j + 7) / 8) h ≤ 2 ^ NMB0 :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have b4 : Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) ≤ 1792 ^ τ :=
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have b4' : Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) ≤ 2 ^ 1792 :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have b23 : Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h ≤ (8 * NMB0) ^ (τ + 1) :=
    calc Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h
        ≤ (8 * NMB0) ^ j * (8 * NMB0) ^ h := Nat.mul_le_mul b2 b3
      _ = (8 * NMB0) ^ (j + h) := (pow_add _ _ _).symm
      _ ≤ (8 * NMB0) ^ (τ + 1) := Nat.pow_le_pow_right hWpos (by omega)
  rcases Nat.lt_or_ge τ 1 with hτ0 | hτge1
  · -- τ = 0 : the term vanishes
    have hτ0' : τ = 0 := by omega
    have hE : 16 * j + 128 * h ≠ 0 := by omega
    rw [hτ0']
    simp only [Nat.cast_zero, zero_div]
    rw [zero_pow hE, min_eq_right zero_le_one, mul_zero]
    exact heps
  rcases Nat.lt_or_ge τ 2 with hτlt2 | hτge2
  · -- τ = 1, not the leading term
    have hτ1' : τ = 1 := by omega
    have hi0 : i = 0 := by omega
    have hE : 144 ≤ 16 * j + 128 * h := by omega
    refine closing c τ _ 144 ((8 * NMB0) ^ 2 * 1792) 1 1778 (by norm_num) (by norm_num)
      (by omega) hE ?_ (by rw [hτ1']; exact hchk0)
    rw [mul_one, hcdef, hi0, hτ1']
    have hb23 : Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h ≤ (8 * NMB0) ^ 2 := by
      have := b23; rw [hτ1'] at this; exact this
    calc Nat.choose 112 0 * Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h *
          Nat.choose (16 * 112 - 16 * 0) (1 - 16 * 0)
        = (Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h) * 1792 := by
          norm_num
      _ ≤ (8 * NMB0) ^ 2 * 1792 := Nat.mul_le_mul_right _ hb23
  rcases Nat.lt_or_ge τ 301 with hτsmall | hτlarge
  · -- 2 ≤ τ ≤ 300
    refine closing c τ _ (e1 τ) (112 ^ (τ / 16) * (8 * NMB0) ^ (τ + 1) * 1792 ^ τ) 1 1778
      (by norm_num) (by norm_num) (by omega) (by unfold e1; omega) ?_
      (by rw [one_mul]; exact hchk1 τ hτsmall hτge2)
    rw [mul_one, hcdef]
    calc Nat.choose 112 i * Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h *
          Nat.choose (16 * 112 - 16 * i) (τ - 16 * i)
        = Nat.choose 112 i * (Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h) *
          Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) := by ring
      _ ≤ 112 ^ (τ / 16) * (8 * NMB0) ^ (τ + 1) * 1792 ^ τ :=
          Nat.mul_le_mul (Nat.mul_le_mul b1 b23) b4
  · -- 300 < τ ≤ τmax
    have hdesc : Nat.choose (8 * NMB) j * 2 ^ kF ≤ (8 * NMB0) ^ J0 :=
      calc Nat.choose (8 * NMB) j * 2 ^ kF
          ≤ Nat.choose (8 * NMB0) J0 * Nat.factorial J0 :=
            Nat.mul_le_mul ((Nat.choose_le_choose j hW).trans (choose_le_choose_half hj hJ)) hF
        _ = (8 * NMB0).descFactorial J0 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ (8 * NMB0) ^ J0 := Nat.descFactorial_le_pow _ _
    refine closing c τ _ (e2 J0 τ) (2 ^ (1904 + NMB0) * (8 * NMB0) ^ J0) (2 ^ kF) 1778
      (by norm_num) (by positivity) (by omega) (by unfold e2; omega) ?_
      (hchk2 τ (by omega) (by omega))
    rw [hcdef]
    calc Nat.choose 112 i * Nat.choose (8 * NMB) j * Nat.choose (NMB - (j + 7) / 8) h *
          Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) * 2 ^ kF
        = Nat.choose 112 i * Nat.choose (16 * 112 - 16 * i) (τ - 16 * i) *
          Nat.choose (NMB - (j + 7) / 8) h * (Nat.choose (8 * NMB) j * 2 ^ kF) := by ring
      _ ≤ 2 ^ 112 * 2 ^ 1792 * 2 ^ NMB0 * (8 * NMB0) ^ J0 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b1' b4') b3') hdesc
      _ = 2 ^ (1904 + NMB0) * (8 * NMB0) ^ J0 := by
          rw [← pow_add, ← pow_add]

end Numerics



section Rows

theorem pPriv_nonneg (n NMB kmax CAND : ℕ) : 0 ≤ pPriv n NMB kmax CAND :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    term_nonneg _ _ _ _ _ _

theorem sum_indicator_le (s1 s2 s3 : Finset ℕ) (L : ℚ) (hL : 0 ≤ L) (a b c : ℕ) :
    (∑ i ∈ s1, ∑ j ∈ s2, ∑ h ∈ s3, if i = a ∧ j = b ∧ h = c then L else 0) ≤ L := by
  have e3 : ∀ i j, (∑ h ∈ s3, if i = a ∧ j = b ∧ h = c then L else 0) ≤
      if i = a ∧ j = b then L else 0 := by
    intro i j
    by_cases hij : i = a ∧ j = b
    · simp only [hij.1, hij.2, true_and, and_self, ite_true]
      rw [Finset.sum_ite_eq' s3 c (fun _ => L)]
      split_ifs
      · exact le_rfl
      · exact hL
    · have : ∀ h, ¬ (i = a ∧ j = b ∧ h = c) := fun h hh => hij ⟨hh.1, hh.2.1⟩
      simp [this, hij]
  have e2 : ∀ i, (∑ j ∈ s2, ∑ h ∈ s3, if i = a ∧ j = b ∧ h = c then L else 0) ≤
      if i = a then L else 0 := by
    intro i
    refine (Finset.sum_le_sum fun j _ => e3 i j).trans ?_
    by_cases hi : i = a
    · simp only [hi, true_and, ite_true]
      rw [Finset.sum_ite_eq' s2 b (fun _ => L)]
      split_ifs
      · exact le_rfl
      · exact hL
    · simp [hi]
  refine (Finset.sum_le_sum fun i _ => e2 i).trans ?_
  rw [Finset.sum_ite_eq' s1 a (fun _ => L)]
  split_ifs
  · exact le_rfl
  · exact hL

/-- The leading term `(i, j, h) = (0, 2, 0)`: two words with all 32 coordinates on one pad. -/
theorem term_lead (NMB : ℕ) :
    term 112 NMB 1778 0 2 0 = ((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 := by
  unfold term fTerm
  rw [ite_eq_left (by unfold Valid; omega)]
  unfold qTerm
  have h1 : ((((0 + 2 + 0 - 1 : ℕ) : ℚ) / (1778 : ℕ)) ^ (16 * 2 + 128 * 0)) = 1 / 1778 ^ 32 := by
    norm_num
  rw [h1, min_eq_right (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))]
  norm_num
  ring

/-- `p_priv` is its leading term up to `2^-400` per index triple. -/
theorem pPriv_le_lead (NMB0 J0 τmax kF : ℕ) (hW0 : 0 < NMB0) (hJ : J0 ≤ 8 * NMB0 / 2)
    (hF : 2 ^ kF ≤ Nat.factorial J0) (hτmax : τmax ≤ 1778)
    (hmax : ∀ τ i j h : ℕ, 16 * i ≤ τ → τ + 1 = i + j + h → j ≤ J0 → h + (j + 7) / 8 ≤ NMB0 →
      τ ≤ τmax)
    (hchk0 : (8 * NMB0) ^ 2 * 1792 * 1 ^ 144 * 2 ^ 400 ≤ 1 * 1778 ^ 144)
    (hchk1 : ∀ τ < 301, 2 ≤ τ →
      112 ^ (τ / 16) * (8 * NMB0) ^ (τ + 1) * 1792 ^ τ * τ ^ e1 τ * 2 ^ 400 ≤ 1778 ^ e1 τ)
    (hchk2 : ∀ τ < τmax + 1, 300 < τ →
      2 ^ (1904 + NMB0) * (8 * NMB0) ^ J0 * τ ^ e2 J0 τ * 2 ^ 400 ≤ 2 ^ kF * 1778 ^ e2 J0 τ)
    (NMB kmax : ℕ) (hNMB : NMB ≤ NMB0) (hk : 8 * kmax ≤ J0) :
    pPriv 112 NMB kmax 1778 ≤ ((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
      ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400 := by
  set L := term 112 NMB 1778 0 2 0 with hL
  have hL0 : 0 ≤ L := term_nonneg _ _ _ _ _ _
  have hterm : ∀ i ∈ range (112 + 1), ∀ j ∈ range (8 * kmax + 1), ∀ h ∈ range (NMB + 1),
      term 112 NMB 1778 i j h ≤ (if i = 0 ∧ j = 2 ∧ h = 0 then L else 0) + 1 / 2 ^ 400 := by
    intro i _ j hj h _
    rw [mem_range] at hj
    by_cases hlead : i = 0 ∧ j = 2 ∧ h = 0
    · rw [ite_eq_left hlead, hlead.1, hlead.2.1, hlead.2.2]
      exact le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (by norm_num) 400))
    · rw [ite_eq_right hlead, zero_add]
      exact term_le_eps NMB0 J0 τmax kF hW0 hJ hF hτmax hmax hchk0 hchk1 hchk2 NMB hNMB i j h
        (by omega) hlead
  unfold pPriv
  calc ∑ i ∈ range (112 + 1), ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1),
        term 112 NMB 1778 i j h
      ≤ ∑ i ∈ range (112 + 1), ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1),
        ((if i = 0 ∧ j = 2 ∧ h = 0 then L else 0) + 1 / 2 ^ 400) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun h hh =>
          hterm i hi j hj h hh
    _ = (∑ i ∈ range (112 + 1), ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1),
          (if i = 0 ∧ j = 2 ∧ h = 0 then L else 0)) +
        ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ L + ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400 :=
        add_le_add_left (sum_indicator_le _ _ _ L hL0 0 2 0) _
    _ = _ := by rw [hL, term_lead]

/-! ### Kernel-checked numeric certificates (no `native_decide`) -/

theorem fac768 : 2 ^ 6259 ≤ Nat.factorial 768 := by decide +kernel
theorem fac1024 : 2 ^ 8769 ≤ Nat.factorial 1024 := by decide +kernel

theorem chk0_A : (8 * 487) ^ 2 * 1792 * 1 ^ 144 * 2 ^ 400 ≤ 1 * 1778 ^ 144 := by decide +kernel
theorem chk0_B : (8 * 896) ^ 2 * 1792 * 1 ^ 144 * 2 ^ 400 ≤ 1 * 1778 ^ 144 := by decide +kernel

theorem chk1_A : ∀ τ < 301, 2 ≤ τ →
    112 ^ (τ / 16) * (8 * 487) ^ (τ + 1) * 1792 ^ τ * τ ^ e1 τ * 2 ^ 400 ≤ 1778 ^ e1 τ := by
  decide +kernel
theorem chk1_B : ∀ τ < 301, 2 ≤ τ →
    112 ^ (τ / 16) * (8 * 896) ^ (τ + 1) * 1792 ^ τ * τ ^ e1 τ * 2 ^ 400 ≤ 1778 ^ e1 τ := by
  decide +kernel

theorem chk2_A : ∀ τ < 1474 + 1, 300 < τ →
    2 ^ (1904 + 487) * (8 * 487) ^ 1024 * τ ^ e2 1024 τ * 2 ^ 400 ≤
      2 ^ 8769 * 1778 ^ e2 1024 τ := by
  decide +kernel
theorem chk2_B : ∀ τ < 1671 + 1, 300 < τ →
    2 ^ (1904 + 896) * (8 * 896) ^ 768 * τ ^ e2 768 τ * 2 ^ 400 ≤
      2 ^ 6259 * 1778 ^ e2 768 τ := by
  decide +kernel

/-- Rows with `NMB ≤ 487`, `kmax ≤ 128` (covers the four sizes of `N = 2^16`). -/
theorem pPriv_le_A (NMB kmax : ℕ) (hNMB : NMB ≤ 487) (hk : kmax ≤ 128) :
    pPriv 112 NMB kmax 1778 ≤ ((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
      ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400 :=
  pPriv_le_lead 487 1024 1474 8769 (by norm_num) (by norm_num) fac1024 (by norm_num)
    (by intro τ i j h h1 h2 h3 h4; omega) chk0_A chk1_A chk2_A NMB kmax hNMB (by omega)

/-- Rows with `NMB ≤ 896`, `kmax ≤ 96` (covers `N = 2^17` and `N = 2^13`). -/
theorem pPriv_le_B (NMB kmax : ℕ) (hNMB : NMB ≤ 896) (hk : kmax ≤ 96) :
    pPriv 112 NMB kmax 1778 ≤ ((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
      ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400 :=
  pPriv_le_lead 896 768 1671 6259 (by norm_num) (by norm_num) fac768 (by norm_num)
    (by intro τ i j h h1 h2 h3 h4; omega) chk0_B chk1_B chk2_B NMB kmax hNMB (by omega)

end Rows



section Final

/-- The leading term is a lower bound: the estimates below are two-sided. -/
theorem lead_le_pPriv (NMB kmax : ℕ) (hk : 1 ≤ kmax) :
    ((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 ≤ pPriv 112 NMB kmax 1778 := by
  rw [← term_lead]
  unfold pPriv
  have h3 : term 112 NMB 1778 0 2 0 ≤ ∑ h ∈ range (NMB + 1), term 112 NMB 1778 0 2 h :=
    Finset.single_le_sum (f := fun h => term 112 NMB 1778 0 2 h)
      (fun h _ => term_nonneg _ _ _ _ _ _) (mem_range.2 (by omega))
  have h2 : (∑ h ∈ range (NMB + 1), term 112 NMB 1778 0 2 h) ≤
      ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1), term 112 NMB 1778 0 j h :=
    Finset.single_le_sum (f := fun j => ∑ h ∈ range (NMB + 1), term 112 NMB 1778 0 j h)
      (fun j _ => Finset.sum_nonneg fun h _ => term_nonneg _ _ _ _ _ _) (mem_range.2 (by omega))
  have h1 : (∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1), term 112 NMB 1778 0 j h) ≤
      ∑ i ∈ range (112 + 1), ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1),
        term 112 NMB 1778 i j h :=
    Finset.single_le_sum
      (f := fun i => ∑ j ∈ range (8 * kmax + 1), ∑ h ∈ range (NMB + 1), term 112 NMB 1778 i j h)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun h _ =>
        term_nonneg _ _ _ _ _ _) (mem_range.2 (by omega))
  exact h3.trans (h2.trans h1)

/-- Monotonicity of the explicit bound in the row parameters. -/
theorem bound_mono {NMB kmax NMB0 k0 : ℕ} (hN : NMB ≤ NMB0) (hk : kmax ≤ k0) :
    ((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
      ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400 ≤
    ((8 * NMB0).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
      ((113 * (8 * k0 + 1) * (NMB0 + 1) : ℕ) : ℚ) / 2 ^ 400 := by
  have h1 : (8 * NMB).choose 2 ≤ (8 * NMB0).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h2 : 113 * (8 * kmax + 1) * (NMB + 1) ≤ 113 * (8 * k0 + 1) * (NMB0 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have h1' : ((8 * NMB).choose 2 : ℚ) ≤ ((8 * NMB0).choose 2 : ℚ) := by exact_mod_cast h1
  have h2' : ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) ≤
      ((113 * (8 * k0 + 1) * (NMB0 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
  gcongr

/-! ### The eight parameter rows of the table of Theorem P, rule P_80 -/

/-- Reduction of a numeric row bound to an inequality between natural numbers. -/
theorem row_bound (NMB kmax k m : ℕ)
    (h : ((8 * NMB * (8 * NMB - 1) / 2 * 1792) * 2 ^ 400 +
      (113 * (8 * kmax + 1) * (NMB + 1)) * 1778 ^ 32) ^ m * 2 ^ k ≤ (1778 ^ 32 * 2 ^ 400) ^ m) :
    (((8 * NMB).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
      ((113 * (8 * kmax + 1) * (NMB + 1) : ℕ) : ℚ) / 2 ^ 400) ^ m ≤ 1 / 2 ^ k := by
  rw [Nat.choose_two_right]
  set A : ℕ := 8 * NMB * (8 * NMB - 1) / 2 * 1792 with hA
  set Bn : ℕ := 113 * (8 * kmax + 1) * (NMB + 1) with hBn
  have hD : (0 : ℚ) < ((1778 ^ 32 * 2 ^ 400 : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) 32) (pow_pos (by norm_num) 400)
  have e : ((8 * NMB * (8 * NMB - 1) / 2 : ℕ) : ℚ) * 1792 / 1778 ^ 32 + (Bn : ℚ) / 2 ^ 400 =
      ((A * 2 ^ 400 + Bn * 1778 ^ 32 : ℕ) : ℚ) / ((1778 ^ 32 * 2 ^ 400 : ℕ) : ℚ) := by
    rw [hA]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_add_div _ _ (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      mul_comm ((1778 : ℚ) ^ 32) (Bn : ℚ)]
  rw [e, div_pow, div_le_div_iff₀ (pow_pos hD m) (pow_pos (by norm_num) k), one_mul]
  exact_mod_cast h

theorem num_29 : ((8 * 29).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
    ((113 * (8 * 96 + 1) * (29 + 1) : ℕ) : ℚ) / 2 ^ 400 ≤ 1 / 2 ^ 319 := by
  have h := row_bound 29 96 319 1 (by decide +kernel)
  rwa [pow_one] at h
theorem num_487 : ((8 * 487).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
    ((113 * (8 * 128 + 1) * (487 + 1) : ℕ) : ℚ) / 2 ^ 400 ≤ 1 / 2 ^ 311 := by
  have h := row_bound 487 128 311 1 (by decide +kernel)
  rwa [pow_one] at h
theorem num_896 : ((8 * 896).choose 2 : ℚ) * 1792 / 1778 ^ 32 +
    ((113 * (8 * 96 + 1) * (896 + 1) : ℕ) : ℚ) / 2 ^ 400 ≤ 1 / 2 ^ 310 := by
  have h := row_bound 896 96 310 1 (by decide +kernel)
  rwa [pow_one] at h

/-- `N = 2^13` (3,692 words): any `NMB ≤ 29`, `kmax ≤ 96`. -/
theorem pPriv_le_319 (NMB kmax : ℕ) (hNMB : NMB ≤ 29) (hk : kmax ≤ 96) :
    pPriv 112 NMB kmax 1778 ≤ 1 / 2 ^ 319 :=
  (pPriv_le_B NMB kmax (by omega) hk).trans ((bound_mono hNMB hk).trans num_29)

/-- `N = 2^16` (all four sizes): any `NMB ≤ 487`, `kmax ≤ 128`. -/
theorem pPriv_le_311 (NMB kmax : ℕ) (hNMB : NMB ≤ 487) (hk : kmax ≤ 128) :
    pPriv 112 NMB kmax 1778 ≤ 1 / 2 ^ 311 :=
  (pPriv_le_A NMB kmax hNMB hk).trans ((bound_mono hNMB hk).trans num_487)

/-- `N = 2^17` (all three sizes) and everything below: any `NMB ≤ 896`, `kmax ≤ 96`. -/
theorem pPriv_le_310 (NMB kmax : ℕ) (hNMB : NMB ≤ 896) (hk : kmax ≤ 96) :
    pPriv 112 NMB kmax 1778 ≤ 1 / 2 ^ 310 :=
  (pPriv_le_B NMB kmax hNMB hk).trans ((bound_mono hNMB hk).trans num_896)

/-! The table of Theorem P (column `rw = 80`) to three decimals:
`p_priv ≤ 2^(-k/1000)`, stated as `p_priv ^ 1000 ≤ 2^(-k)`. -/

theorem table_3692 : pPriv 112 29 29 1778 ^ 1000 ≤ 1 / 2 ^ 319956 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_B 29 29 (by norm_num) (by norm_num))
    1000).trans (row_bound 29 29 319956 1000 (by decide +kernel))
theorem table_30916 : pPriv 112 242 128 1778 ^ 1000 ≤ 1 / 2 ^ 313828 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_A 242 128 (by norm_num) (by norm_num))
    1000).trans (row_bound 242 128 313828 1000 (by decide +kernel))
theorem table_34525 : pPriv 112 270 128 1778 ^ 1000 ≤ 1 / 2 ^ 313512 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_A 270 128 (by norm_num) (by norm_num))
    1000).trans (row_bound 270 128 313512 1000 (by decide +kernel))
theorem table_51931 : pPriv 112 406 128 1778 ^ 1000 ≤ 1 / 2 ^ 312335 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_A 406 128 (by norm_num) (by norm_num))
    1000).trans (row_bound 406 128 312335 1000 (by decide +kernel))
theorem table_62280 : pPriv 112 487 128 1778 ^ 1000 ≤ 1 / 2 ^ 311810 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_A 487 128 (by norm_num) (by norm_num))
    1000).trans (row_bound 487 128 311810 1000 (by decide +kernel))
theorem table_69332 : pPriv 112 542 96 1778 ^ 1000 ≤ 1 / 2 ^ 311501 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_B 542 96 (by norm_num) (by norm_num))
    1000).trans (row_bound 542 96 311501 1000 (by decide +kernel))
theorem table_100656 : pPriv 112 787 96 1778 ^ 1000 ≤ 1 / 2 ^ 310425 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_B 787 96 (by norm_num) (by norm_num))
    1000).trans (row_bound 787 96 310425 1000 (by decide +kernel))
theorem table_114581 : pPriv 112 896 96 1778 ^ 1000 ≤ 1 / 2 ^ 310051 :=
  (pow_le_pow_left₀ (pPriv_nonneg _ _ _ _) (pPriv_le_B 896 96 (by norm_num) (by norm_num))
    1000).trans (row_bound 896 96 310051 1000 (by decide +kernel))

/-! ### Theorem P for rule P_80 -/

variable {PW B : Type*} [Fintype PW] [DecidableEq PW] [Fintype B] [DecidableEq B]
variable (cand : Lane → Finset (Pad PW))

/-- **Theorem P, rule P_80, `N = 2^17` and below** (`NMB ≤ 896`, `kmax ≤ 96`). -/
theorem theoremP_P80_310 (hPW : Fintype.card PW = 112) (hc : ∀ lam, 1778 ≤ (cand lam).card)
    (kmax : ℕ) (hB : Fintype.card B ≤ 896) (hk : kmax ≤ 96) :
    (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) / Nat.card (Mixer B cand) ≤
      1 / 2 ^ 310 := by
  have h := theoremP (B := B) cand 1778 (by norm_num) hc kmax
  rw [hPW] at h
  exact h.trans (pPriv_le_310 _ _ hB hk)

/-- **Theorem P, rule P_80, `N = 2^16`** (`NMB ≤ 487`, `kmax ≤ 128`). -/
theorem theoremP_P80_311 (hPW : Fintype.card PW = 112) (hc : ∀ lam, 1778 ≤ (cand lam).card)
    (kmax : ℕ) (hB : Fintype.card B ≤ 487) (hk : kmax ≤ 128) :
    (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) / Nat.card (Mixer B cand) ≤
      1 / 2 ^ 311 := by
  have h := theoremP (B := B) cand 1778 (by norm_num) hc kmax
  rw [hPW] at h
  exact h.trans (pPriv_le_311 _ _ hB hk)

/-- **Theorem P, rule P_80, `N = 2^13`** (`NMB ≤ 29`, `kmax ≤ 96`, in particular all blocks). -/
theorem theoremP_P80_319 (hPW : Fintype.card PW = 112) (hc : ∀ lam, 1778 ≤ (cand lam).card)
    (kmax : ℕ) (hB : Fintype.card B ≤ 29) (hk : kmax ≤ 96) :
    (Nat.card {ω : Mixer B cand // Bad cand kmax ω} : ℚ) / Nat.card (Mixer B cand) ≤
      1 / 2 ^ 319 := by
  have h := theoremP (B := B) cand 1778 (by norm_num) hc kmax
  rw [hPW] at h
  exact h.trans (pPriv_le_319 _ _ hB hk)

/-! ### The candidate lists of the code -/

/-- Under rule P_80 every final lane has exactly 1,778 candidates. -/
theorem candList_length_P80 : ∀ lane < 128, (candList 1280 3072 128 lane).length = 1778 := by
  decide +kernel

theorem candList_nodup (R P lanes lane : ℕ) : (candList R P lanes lane).Nodup :=
  (List.nodup_range' (step := 1)).filter _

end Final

/-! ## Sanity: the bad event is not vacuous -/

section Sanity

/-- Non-vacuity of the model: with one block and a mixer sending every coordinate to the same
pad, the family of two mixed words is admissible and has no saturating matching. -/
theorem bad_nonvacuous :
    ∃ ω : Mixer (Fin 1) (fun _ : Lane => (univ : Finset (Pad (Fin 1)))),
      Bad (fun _ : Lane => (univ : Finset (Pad (Fin 1)))) 1 ω := by
  let p0 : {p // p ∈ (univ : Finset (Pad (Fin 1)))} := ⟨(0, 0), mem_univ _⟩
  let ω : Mixer (Fin 1) (fun _ : Lane => (univ : Finset (Pad (Fin 1)))) :=
    fun _ => ⟨fun _ => p0, fun a b _ => Subsingleton.elim a b⟩
  let g0 : Grp (Fin 1) (Fin 1) := Sum.inr (Sum.inl (0, 0))
  let g1 : Grp (Fin 1) (Fin 1) := Sum.inr (Sum.inl (0, 1))
  refine ⟨ω, {g0, g1}, ⟨?_, ?_⟩, ?_⟩
  · intro b v _ h
    simp [g0, g1] at h
  · exact (card_le_univ _).trans (by simp)
  · rintro ⟨f, hinj, hf⟩
    have h0 := hf ⟨g0, by simp⟩
    have h1 := hf ⟨g1, by simp⟩
    have e0 : f ⟨g0, by simp⟩ = (0, 0) := by
      simp [nbr, mixPad, g0, ω, p0] at h0
      exact h0.symm
    have e1 : f ⟨g1, by simp⟩ = (0, 0) := by
      simp [nbr, mixPad, g1, ω, p0] at h1
      exact h1.symm
    have := hinj (e0.trans e1.symm)
    simp [g0, g1] at this

end Sanity

end PrivateReserve
end HinokiZK
