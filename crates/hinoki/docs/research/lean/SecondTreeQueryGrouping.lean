import SecondTreeClearTape
import Mathlib.Algebra.Polynomial.Roots

/-!
# Grouping discrete BEEP queries

Adjacent query fibers share the high novel-basis factors. Keep a row
and carry the fold when both children are available. For a fully opened
group the carried fold is a public relation.
-/

namespace Hinoki.SecondTreeHiding

open Polynomial LinearMap Module

variable {K : Type*} [Field K]

private theorem spanUp (x : ℕ → K) {a b : ℕ} (h : a ≤ b)
    {v : K} (small : binarySpan x a v) : binarySpan x b v := by
  induction b, h using Nat.le_induction with
  | base => exact small
  | succ _ _ ih => exact Or.inl ih

private theorem novelZero (x : ℕ → K) (n : ℕ) : novel x n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [novel, if_pos (pow_pos (by decide) n), ih]

private theorem packedLess (low high i j : ℕ) (inLane : j < 2 ^ low) :
    2 ^ low * i + j < 2 ^ (low + high) ↔ i < 2 ^ high := by
  rw [pow_add]
  constructor
  · intro h
    by_contra! h'
    have le := Nat.mul_le_mul_left (2 ^ low) h'
    omega
  · intro h
    calc
      _ < 2 ^ low * (i + 1) := by rw [Nat.mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ h

private theorem packedSub (low high i j : ℕ) (h : 2 ^ high ≤ i) :
    2 ^ low * i + j - 2 ^ (low + high) = 2 ^ low * (i - 2 ^ high) + j := by
  have le := Nat.mul_le_mul_left (2 ^ low) h
  rw [pow_add, Nat.mul_sub_left_distrib]
  omega

/-- Low-bit lane factors separate from the outer factors of a novel
basis entry. This is a polynomial identity. -/
theorem novelLowFactor (x : ℕ → K) (d n b lane : ℕ) (inBlock : b < 2 ^ n)
    (inLane : lane < 2 ^ d) :
    novel x (d + n) (2 ^ d * b + lane) =
      novel x d lane * novel x (d + n) (2 ^ d * b) := by
  induction n generalizing b with
  | zero =>
    have h : b = 0 := by simpa using inBlock
    simp [h, novelZero]
  | succ n ih =>
    have low := packedLess d n b lane inLane
    have lowZero := packedLess d n b 0 (Nat.two_pow_pos _)
    rw [add_zero] at lowZero
    rw [Nat.add_succ]
    simp only [novel]
    by_cases hb : b < 2 ^ n
    · rw [if_pos (low.mpr hb), if_pos (lowZero.mpr hb), ih _ hb]
    · have lower : b - 2 ^ n < 2 ^ n := by rw [pow_succ] at inBlock; omega
      have zeroSub := packedSub d n b 0 (Nat.le_of_not_gt hb)
      simp only [add_zero] at zeroSub
      rw [if_neg (fun h => hb (low.mp h)), if_neg (fun h => hb (lowZero.mp h)),
        packedSub d n b lane (Nat.le_of_not_gt hb), zeroSub, ih _ lower, mul_assoc]

/-- A change in the span of the low coordinates leaves every outer
factor unchanged. -/
theorem outerFactorInvariant (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n b : ℕ) (point shift : K) (within : binarySpan x d shift) (inRange : b < 2 ^ n) :
    (novel x (d + n) (2 ^ d * b)).eval (point + shift) =
      (novel x (d + n) (2 ^ d * b)).eval point := by
  induction n generalizing b with
  | zero =>
    have h : b = 0 := by simpa using inRange
    simp [h, novelZero]
  | succ n ih =>
    have low := packedLess d n b 0 (Nat.two_pow_pos _)
    simp only [add_zero] at low
    rw [Nat.add_succ, novel]
    by_cases h : b < 2 ^ n
    · rw [if_pos (low.mpr h)]
      exact ih b h
    · have lower : b - 2 ^ n < 2 ^ n := by rw [pow_succ] at inRange; omega
      have cut := packedSub d n b 0 (Nat.le_of_not_gt h)
      simp only [add_zero] at cut
      rw [if_neg (fun h' => h (low.mp h')), cut]
      simp only [eval_mul, eval_C, ih _ lower]
      rw [subspaceAdd x binary, (subspaceZero x binary _ _).mpr
        (spanUp x (Nat.le_add_right d n) within), add_zero]

/-- Read one column per outer block with the lower `d` bits of the
basis index zero. -/
noncomputable def groupedRead (x : ℕ → K) (d n : ℕ) (coefficient : ℕ → K)
    (point : K) : K :=
  ∑ b ∈ Finset.range (2 ^ n), coefficient b * (novel x (d + n) (2 ^ d * b)).eval point

/-- Project the higher coordinates through the subspace polynomial for
the bits already grouped. -/
noncomputable def quotientBasis (x : ℕ → K) (d : ℕ) (i : ℕ) : K :=
  (subspacePoly x d).eval (x (d + i))

/-- The subspace polynomial at a later stage factors through the
quotient by the low-coordinate span. -/
theorem subspaceQuotient (x : ℕ → K) (d n : ℕ) :
    subspacePoly x (d + n) =
      (subspacePoly (quotientBasis x d) n).comp (subspacePoly x d) := by
  induction n with
  | zero => simp [subspacePoly]
  | succ n ih =>
    have same : normalizer x (d + n) = normalizer (quotientBasis x d) n := by
      simp only [normalizer, ih, eval_comp, quotientBasis]
    simp only [normalizer] at same
    rw [Nat.add_succ, subspacePoly, subspacePoly, mul_comp, Polynomial.add_comp, C_comp,
      ← ih, ← same]

private theorem normalizerQuotient (x : ℕ → K) (d n : ℕ) :
    normalizer x (d + n) = normalizer (quotientBasis x d) n := by
  simp only [normalizer, subspaceQuotient x d n, eval_comp, quotientBasis]

/-- The upper-column basis in a group is exactly the ordinary novel
basis in the quotient evaluation variable. -/
theorem novelQuotient (x : ℕ → K) (d n b : ℕ) (valid : b < 2 ^ n) :
    novel x (d + n) (2 ^ d * b) =
      (novel (quotientBasis x d) n b).comp (subspacePoly x d) := by
  induction n generalizing b with
  | zero =>
    have only : b = 0 := by simpa using valid
    simp [only, novelZero]
  | succ n ih =>
    have bounds := packedLess d n b 0 (Nat.two_pow_pos _)
    rw [add_zero] at bounds
    rw [Nat.add_succ, novel, novel]
    by_cases h : b < 2 ^ n
    · rw [if_pos (bounds.mpr h), if_pos h, ih _ h]
    · have smaller : b - 2 ^ n < 2 ^ n := by rw [pow_succ] at valid; omega
      have subtract := packedSub d n b 0 (le_of_not_gt h)
      rw [add_zero, add_zero] at subtract
      rw [if_neg (fun before => h (bounds.mp before)), if_neg h, subtract, ih _ smaller,
        mul_comp, mul_comp, C_comp, ← subspaceQuotient, normalizerQuotient]

private theorem quotientOffset (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n p : ℕ) :
    (subspacePoly x d).eval (rowOffset (fun i => x (d + i)) n p) =
      rowOffset (quotientBasis x d) n p := by
  induction n generalizing p with
  | zero =>
    have spanZero (i : ℕ) : binarySpan x i 0 := by
      induction i with
      | zero => rfl
      | succ _ ih => exact Or.inl ih
    exact (subspaceZero x binary d 0).mpr (spanZero d)
  | succ n ih =>
    rw [rowOffset, rowOffset]
    split_ifs
    · exact ih _
    · rw [subspaceAdd x binary, ih]
      rfl

/-- Grouped queries read ordinary evaluations at the parent positions,
with the higher-coordinate domain mapped through the quotient. -/
theorem groupedReadAtParent (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n parent lane : ℕ) (valid : parent < 2 ^ n) (inLane : lane < 2 ^ d)
    (coefficient : ℕ → K) :
    groupedRead x d n coefficient (rowOffset x (d + n) (parent * 2 ^ d + lane)) =
      (lanePolynomial (quotientBasis x d) n coefficient).eval
        (rowOffset (quotientBasis x d) n parent) := by
  simp only [groupedRead, lanePolynomial, eval_finsetSum, eval_C, eval_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [novelQuotient x d n b (Finset.mem_range.mp hb), eval_comp,
    rowOffsetSplit x d n parent lane valid inLane, subspaceAdd x binary,
    (subspaceZero x binary d _).mpr (rowOffsetInSpan x binary d lane), add_zero,
    quotientOffset x binary]

private theorem quotientIndependent (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n : ℕ) (independent : ∀ i < d + n, ¬ binarySpan x i (x i)) (i : ℕ) (hi : i < n) :
    ¬ binarySpan (quotientBasis x d) i (quotientBasis x d i) := by
  intro span
  have zero : normalizer (quotientBasis x d) i = 0 :=
    (subspaceZero (quotientBasis x d) binary i _).mpr span
  rw [← normalizerQuotient] at zero
  exact normalizerNonzero x binary (d + i) (independent (d + i) (by omega)) zero

/-- Distinct parent indices stay distinct in the quotient whenever the
original coordinate basis is independent. -/
theorem quotientParentInjective (x : ℕ → K) (binary : ∀ a : K, a + a = 0) (d n : ℕ)
    (independent : ∀ i < d + n, ¬ binarySpan x i (x i)) (p q : Fin (2 ^ n))
    (same : rowOffset (quotientBasis x d) n p.val = rowOffset (quotientBasis x d) n q.val) :
    p = q := by
  exact Fin.ext (rowOffsetInjective (quotientBasis x d) binary n
    (quotientIndependent x binary d n independent) p.isLt q.isLt same)

/-- A single grouped evaluation family can prescribe all selected parent
values using a free coefficient prefix of at least that size. -/
theorem groupedPrefixSurjective (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n m : ℕ) (independent : ∀ i < d + n, ¬ binarySpan x i (x i))
    (parents : Finset (Fin (2 ^ n))) (room : parents.card ≤ m) (fits : m ≤ 2 ^ n)
    (target : Fin (2 ^ n) → K) :
    ∃ coefficient : ℕ → K, (∀ j ≥ m, coefficient j = 0) ∧
      ∀ parent ∈ parents, ∀ lane < 2 ^ d,
        groupedRead x d n coefficient (rowOffset x (d + n) (parent.val * 2 ^ d + lane)) =
          target parent := by
  classical
  let y := quotientBasis x d
  let points := fun p : Fin (2 ^ n) => rowOffset y n p.val
  have distinct : Set.InjOn points parents := fun p _ q _ =>
    quotientParentInjective x binary d n independent p q
  let poly := Lagrange.interpolate parents points target
  have small : poly.degree < (m : WithBot ℕ) :=
    (Lagrange.degree_interpolate_lt target distinct).trans_le (WithBot.coe_le_coe.mpr room)
  have normal : ∀ i < n, normalizer y i ≠ 0 :=
    fun i hi => normalizerNonzero y binary i (quotientIndependent x binary d n independent i hi)
  have fromPrefix : poly ∈ Submodule.span K ((novel y n) '' Set.Iio m) :=
    degreePrefixSpan m (fun j hj => novelDegree y n normal j (hj.trans_le fits)) poly small
  have spanRange : poly ∈ Submodule.span K (Set.range (fun j : Fin m => novel y n j.val)) := by
    apply Submodule.span_mono _ fromPrefix
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨coeffs, represented⟩ := (Submodule.mem_span_range_iff_exists_fun (R := K)).mp spanRange
  let coefficient := fun j => if h : j < m then coeffs ⟨j, h⟩ else 0
  have suffix (j : ℕ) (hj : m ≤ j) : coefficient j = 0 := dif_neg (not_lt.mpr hj)
  have built : lanePolynomial y n coefficient = poly := by
    rw [lanePolynomial, ← represented]
    calc
      _ = ∑ j ∈ Finset.range m, C (coefficient j) * novel y n j := by
        symm
        apply Finset.sum_subset (Finset.range_mono fits)
        intro j _ outside
        rw [suffix j (le_of_not_gt (fun h => outside (Finset.mem_range.mpr h))), C_0, zero_mul]
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        simp only [coefficient, dif_pos j.isLt, smul_eq_C_mul]
  refine ⟨coefficient, suffix, ?_⟩
  intro parent hp lane inLane
  rw [groupedReadAtParent x binary d n parent.val lane parent.isLt inLane, built]
  exact Lagrange.eval_interpolate_at_node target distinct hp

/-- Expose one lower factor and read the two remaining lane polynomials. -/
theorem groupedReadSplit (x : ℕ → K) (d n : ℕ) (coefficient : ℕ → K) (point : K) :
    groupedRead x d (n + 1) coefficient point =
      groupedRead x (d + 1) n (fun b => coefficient (2 * b)) point +
        stageFactor x d point *
          groupedRead x (d + 1) n (fun b => coefficient (2 * b + 1)) point := by
  have same : d + (n + 1) = d + 1 + n := by omega
  have factor : novel x (d + 1) (2 ^ d) = C (normalizer x d)⁻¹ * subspacePoly x d := by
    rw [novel, if_neg (lt_irrefl _), Nat.sub_self, novelZero, one_mul]
  unfold groupedRead
  rw [pow_succ, ClearTape.sumRangePairs, same, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have even : 2 ^ d * (2 * b) = 2 ^ (d + 1) * b := by rw [pow_succ]; ring
  have odd : 2 ^ d * (2 * b + 1) = 2 ^ (d + 1) * b + 2 ^ d := by rw [pow_succ]; ring
  rw [even, odd, novelLowFactor x (d+1) n b (2^d) (Finset.mem_range.mp hb)
    (by rw [pow_succ]; have := Nat.two_pow_pos d; omega), factor]
  simp only [eval_mul, eval_C, stageFactor]
  ring

theorem groupedReadInvariant (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n : ℕ) (coefficient : ℕ → K) (point shift : K) (within : binarySpan x d shift) :
    groupedRead x d n coefficient (point + shift) = groupedRead x d n coefficient point := by
  unfold groupedRead
  apply Finset.sum_congr rfl
  intro b hb
  rw [outerFactorInvariant x binary d n b point shift within (Finset.mem_range.mp hb)]

private theorem selfAtNext (x : ℕ → K) (binary : ∀ a : K, a + a = 0) (d : ℕ) :
    binarySpan x (d + 1) (x d) := by
  have zero (n : ℕ) : binarySpan x n 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact Or.inl ih
  exact Or.inr (by rw [binary]; exact zero d)

/-- The two children differ only by one in the current normalized factor.
Folding the coefficients carries the corresponding interpolation into
the next layer of outer evaluations. -/
theorem groupedCarryValues (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d n : ℕ) (coefficient : ℕ → K) (point challenge : K) (pivot : normalizer x d ≠ 0) :
    let even := groupedRead x (d + 1) n (fun b => coefficient (2 * b)) point
    let odd := groupedRead x (d + 1) n (fun b => coefficient (2 * b + 1)) point
    groupedRead x d (n + 1) coefficient point = even + stageFactor x d point * odd ∧
    groupedRead x d (n + 1) coefficient (point + x d) =
      even + (stageFactor x d point + 1) * odd ∧
    groupedRead x (d + 1) n (fun b => bindPair challenge
      (coefficient (2 * b)) (coefficient (2 * b + 1))) point = bindPair challenge even odd := by
  dsimp only
  refine ⟨groupedReadSplit x d n coefficient point, ?_, ?_⟩
  · rw [groupedReadSplit, groupedReadInvariant x binary _ _ _ point (x d) (selfAtNext x binary d),
      groupedReadInvariant x binary _ _ _ point (x d) (selfAtNext x binary d),
      stageFactorAdd x binary]
    have one : stageFactor x d (x d) = 1 := mul_inv_cancel₀ pivot
    rw [one]
  · simp only [bindPairWeighted binary, groupedRead, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring

/-- For two queried children, at least one child can be kept alongside the
fold. The chosen low factor is public. -/
noncomputable def retainedFactor (challenge factor : K) : K := by
  classical
  exact if challenge - (1 - challenge) * factor = 0 then factor + 1 else factor

theorem retainedFactorPivot (challenge factor : K) :
    challenge - (1 - challenge) * retainedFactor challenge factor ≠ 0 := by
  unfold retainedFactor
  split_ifs with zero
  · intro other
    have step : (challenge - (1 - challenge) * factor) -
        (challenge - (1 - challenge) * (factor + 1)) = 1 - challenge := by ring
    rw [zero, other, sub_zero] at step
    have one : challenge = 1 := (sub_eq_zero.mp step.symm).symm
    simp [one] at zero
  · exact zero

/-- The two child equations and the kept-child plus fold equations
have the same kernel. -/
theorem groupedPairKernel (binary : ∀ a : K, a + a = 0) (challenge factor even odd : K) :
    (even + factor * odd = 0 ∧ even + (factor + 1) * odd = 0) ↔
      (even + retainedFactor challenge factor * odd = 0 ∧ bindPair challenge even odd = 0) := by
  constructor
  · rintro ⟨lo, hi⟩
    have hOdd : odd = 0 := by linear_combination hi - lo
    simp [hOdd] at lo
    simp [hOdd, lo, bindPair]
  · rintro ⟨kept, folded⟩
    rw [bindPairWeighted binary] at folded
    have residue : (challenge - (1 - challenge) * retainedFactor challenge factor) * odd = 0 := by
      linear_combination folded - (1 - challenge) * kept
    have hOdd := (mul_eq_zero.mp residue).resolve_left (retainedFactorPivot challenge factor)
    simp [hOdd] at kept
    simp [hOdd, kept]

/-- Integer siblings at depth `d` have points separated by the basis
vector with index `d`. The `lane` bits are the earlier low bits. -/
theorem siblingPoints (x : ℕ → K) (d n parent lane : ℕ)
    (valid : parent < 2 ^ n) (inLane : lane < 2 ^ d) :
    rowOffset x (d + 1 + n) (parent * 2 ^ (d + 1) + (lane + 2 ^ d)) =
      rowOffset x (d + 1 + n) (parent * 2 ^ (d + 1) + lane) + x d := by
  have low : lane < 2 ^ (d + 1) := by
    rw [pow_succ]
    omega
  have high : lane + 2 ^ d < 2 ^ (d + 1) := by
    rw [pow_succ]
    omega
  rw [rowOffsetSplit x (d + 1) n parent _ valid high,
    rowOffsetSplit x (d + 1) n parent _ valid low]
  rw [rowOffset, if_neg (by omega), Nat.add_sub_cancel, rowOffset, if_pos inLane, add_assoc]

/-- Restrict an evaluation row to the opened lanes of a single group. -/
def openLanes (opened : Finset (Fin 16)) : (Fin 16 → K) →ₗ[K] (↥opened → K) :=
  LinearMap.pi fun i : ↥opened => LinearMap.proj i.val

/-- The held fold does not constrain the opened lanes when an unopened
lane with nonzero weight can absorb their contribution. -/
theorem openLanesAtFixedFold (weight : Fin 16 → K) (opened : Finset (Fin 16))
    (pivot : Fin 16) (closed : pivot ∉ opened) (nonzero : weight pivot ≠ 0) :
    Function.Surjective ((openLanes opened : (Fin 16 → K) →ₗ[K] (↥opened → K)).domRestrict
      (ker (foldLinear weight))) := by
  classical
  intro target
  let assigned : Fin 16 → K := fun i => if h : i ∈ opened then target ⟨i, h⟩ else 0
  let adjustment := -(foldLinear weight assigned) / weight pivot
  let delta : Fin 16 → K := Pi.single pivot adjustment
  have fixed : foldLinear weight (assigned + delta) = 0 := by
    have single : foldLinear weight delta = weight pivot * adjustment := by
      simp [delta, foldLinear, Pi.single_apply, Finset.sum_ite_eq', mul_ite, mul_zero]
    rw [map_add, single]
    change foldLinear weight assigned +
      weight pivot * (-(foldLinear weight assigned) / weight pivot) = 0
    rw [mul_div_cancel₀ _ nonzero, add_neg_cancel]
  refine ⟨⟨assigned + delta, mem_ker.mpr fixed⟩, ?_⟩
  funext i
  have different : i.val ≠ pivot := fun eq => closed (eq ▸ i.property)
  change assigned i.val + delta i.val = target i
  simp [assigned, i.property, delta, different]

/-- For a proper group and nonzero fold weights, every opened lane
contributes one rank after conditioning on the shared fold. -/
theorem openLanesRank (weight : Fin 16 → K) (opened : Finset (Fin 16))
    (proper : opened ≠ Finset.univ) (nonzero : ∀ i, weight i ≠ 0) :
    finrank K (range ((openLanes opened : (Fin 16 → K) →ₗ[K] (↥opened → K)).domRestrict
      (ker (foldLinear weight)))) = opened.card := by
  classical
  have missing : ∃ i, i ∉ opened := by
    by_contra! all
    exact proper (Finset.eq_univ_of_forall all)
  obtain ⟨pivot, closed⟩ := missing
  rw [range_eq_top.mpr (openLanesAtFixedFold weight opened pivot closed (nonzero pivot)),
    finrank_top, finrank_fintype_fun_eq_card K, Fintype.card_coe]

private theorem equalityWeightAllNonzero (x : ℕ → K) (n : ℕ)
    (regular : ∀ i < n, x i ≠ 0 ∧ x i ≠ 1) (j : ℕ) (valid : j < 2 ^ n) :
    equalityWeight x n j ≠ 0 := by
  induction n generalizing j with
  | zero => exact one_ne_zero
  | succ n ih =>
    have earlier (i : ℕ) (hi : i < n) := regular i (by omega)
    have atDepth := regular n (Nat.lt_succ_self n)
    rw [equalityWeight]
    split_ifs with low
    · exact mul_ne_zero (sub_ne_zero.mpr atDepth.2.symm) (ih earlier j low)
    · have rest : j - 2 ^ n < 2 ^ n := by rw [pow_succ] at valid; omega
      exact mul_ne_zero atDepth.1 (ih earlier _ rest)

/-- On the original pad coordinates, a proper set of lanes at an
unopened second-tree row contributes its full rank after the retained
view has been fixed. -/
theorem retainedPadOpenLanesRank (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (independent : ∀ i < log + rate, ¬ binarySpan x i (x i))
    (wide : 7 ≤ log) (fit : 88 ≤ occupied)
    (queries : Finset ℕ) (room : queries.card < 88)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (log + rate))
    (closed : ℕ) (valid : closed < 2 ^ (log + rate)) (unopened : closed ∉ queries)
    (first final : ℕ → K) (nonzero : ∀ i < 4, first i ≠ 0)
    (regular : ∀ i < 4, final i ≠ 0 ∧ final i ≠ 1)
    (lanes : Finset (Fin 16)) (proper : lanes ≠ Finset.univ) :
    finrank K (range ((openLanes lanes).comp
      ((secondPadRow x log rate occupied (weights16 first) closed).domRestrict
        (ker (retainedPadView x log rate occupied queries
          (weights16 first) (weights16 final)))))) = lanes.card := by
  rw [range_comp, retainedPadLeafRange x binary log rate occupied independent wide fit queries
    room inDomain closed valid unopened first final nonzero, ← range_domRestrict]
  exact openLanesRank (weights16 final) lanes proper
    (fun i => equalityWeightAllNonzero final 4 regular i.val i.isLt)

/-- The first query carries the evaluation of the first-folded message
into the grouped algebra, with the position used by the switch batch. -/
theorem foldedFirstQueryGrouped (x : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (source : ℕ → K) (q : Fin tape.firstQueries.length) :
    (∑ i : Fin 16, weights16 tape.challenge i *
      tape.clearField x (.inr (.inr (.inl (q, i)))) source) =
      groupedRead x 0 (tape.packedLog - 4) (fun b => tape.foldedRead 4 b source)
        (rowOffset x (tape.packedLog - 4 + tape.firstRate) (tape.firstQueries.get q).1) := by
  rw [ClearTape.firstQueryFoldReading x tape binary source q]
  simp only [lanePolynomial, eval_finsetSum, eval_mul, eval_C, groupedRead, Nat.zero_add, pow_zero,
    one_mul]

/-- The next coefficient read in the concrete tape model is the same fold
used in the grouped row change of coordinates. -/
theorem groupedTapeCarry (x : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (source : ℕ → K) (d n : ℕ)
    (point : K) (pivot : normalizer x d ≠ 0) :
    let coefficient := fun b => tape.foldedRead (4 + d) b source
    let even := groupedRead x (d + 1) n (fun b => coefficient (2 * b)) point
    let odd := groupedRead x (d + 1) n (fun b => coefficient (2 * b + 1)) point
    groupedRead x d (n + 1) coefficient point = even + stageFactor x d point * odd ∧
    groupedRead x d (n + 1) coefficient (point + x d) =
      even + (stageFactor x d point + 1) * odd ∧
    groupedRead x (d + 1) n (fun b => tape.foldedRead (4 + d + 1) b source) point =
      bindPair (tape.challenge (4 + d)) even odd := by
  simpa only [ClearTape.foldedReadNext tape binary source (4 + d)] using
    groupedCarryValues x binary d n (fun b => tape.foldedRead (4 + d) b source) point
      (tape.challenge (4 + d)) pivot

/-- Leading zero position bits do not change the represented field point. -/
theorem rowOffsetWiden (x : ℕ → K) (low wide q : ℕ) (sizes : low ≤ wide)
    (valid : q < 2 ^ low) : rowOffset x wide q = rowOffset x low q := by
  induction wide with
  | zero => rw [Nat.eq_zero_of_le_zero sizes]
  | succ wide ih =>
    rcases eq_or_lt_of_le sizes with rfl | smaller
    · rfl
    · have le := Nat.lt_succ_iff.mp smaller
      have h := valid.trans_le (Nat.pow_le_pow_right (by decide) le)
      rw [rowOffset, if_pos h, ih le]

/-- A query in the first `2^low` points reads only the first `2^low`
novel-basis entries, even in a wider code. -/
theorem novelVanishOnPrefix (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (low n j : ℕ) (point : K) (within : binarySpan x low point)
    (high : 2 ^ low ≤ j) (valid : j < 2 ^ (low + n)) :
    (novel x (low + n) j).eval point = 0 := by
  induction n generalizing j with
  | zero => rw [Nat.add_zero] at valid; omega
  | succ n ih =>
    rw [Nat.add_succ, novel]
    by_cases lower : j < 2 ^ (low + n)
    · rw [if_pos lower]
      exact ih j high lower
    · rw [if_neg lower, eval_mul, eval_mul,
        (subspaceZero x binary _ _).mpr (spanUp x (Nat.le_add_right low n) within), mul_zero,
        mul_zero]

theorem lanePolynomialOnPrefix (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (low n : ℕ) (coefficient : ℕ → K) (point : K) (within : binarySpan x low point) :
    (lanePolynomial x (low + n) coefficient).eval point =
      (lanePolynomial x low coefficient).eval point := by
  let value := fun j => coefficient j * (novel x (low + n) j).eval point
  simp only [lanePolynomial, eval_finsetSum, eval_mul, eval_C]
  change (∑ j ∈ Finset.range (2 ^ (low + n)), value j) = _
  have subset : Finset.range (2 ^ low) ⊆ Finset.range (2 ^ (low + n)) :=
    Finset.range_mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_right low n))
  have reduce :
      (∑ j ∈ Finset.range (2 ^ low), value j) =
        ∑ j ∈ Finset.range (2 ^ (low + n)), value j := by
    apply Finset.sum_subset subset
    intro j valid larger
    have high : 2 ^ low ≤ j := le_of_not_gt (fun h => larger (Finset.mem_range.mpr h))
    simp only [value, novelVanishOnPrefix x binary low n j point within high
      (Finset.mem_range.mp valid), mul_zero]
  rw [← reduce]
  apply Finset.sum_congr rfl
  intro j hj
  change coefficient j * (novel x (low + n) j).eval point = _
  rw [novelWiden x low (low + n) j (Nat.le_add_right low n) (Finset.mem_range.mp hj)]

/-- In a prefix whose complete evaluation set is known, those values
determine all prefix coefficients. -/
theorem prefixRowsDetermine (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (low : ℕ) (independent : ∀ i < low, ¬ binarySpan x i (x i)) (coefficient : ℕ → K)
    (known : ∀ q < 2 ^ low, (lanePolynomial x low coefficient).eval (rowOffset x low q) = 0) :
    ∀ j < 2 ^ low, coefficient j = 0 := by
  classical
  have normal : ∀ i < low, normalizer x i ≠ 0 :=
    fun i hi => normalizerNonzero x binary i (independent i hi)
  apply lanePolynomialZero x low normal
  by_contra notZero
  let rows := (Finset.range (2 ^ low)).image (rowOffset x low)
  have count : rows.card = 2 ^ low := by
    change ((Finset.range (2 ^ low)).image (rowOffset x low)).card = 2 ^ low
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj eq
    exact rowOffsetInjective x binary low independent (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) eq
  have roots : rows ⊆ (lanePolynomial x low coefficient).roots.toFinset := by
    intro point member
    obtain ⟨q, inRange, rfl⟩ := Finset.mem_image.mp member
    exact Multiset.mem_toFinset.mpr ((mem_roots notZero).mpr
      (known q (Finset.mem_range.mp inRange)))
  have small : (lanePolynomial x low coefficient).degree < ((2 ^ low : ℕ) : WithBot ℕ) := by
    rw [lanePolynomial]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    intro j inRange
    by_cases zero : coefficient j = 0
    · rw [zero, C_0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_C_mul zero, novelDegree x low normal j (Finset.mem_range.mp inRange)]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp inRange)
  have degreeBound := (Finset.card_le_card roots).trans ((Multiset.toFinset_card_le _).trans
    (card_roots' (lanePolynomial x low coefficient)))
  rw [count] at degreeBound
  rw [degree_eq_natDegree notZero] at small
  exact (not_lt_of_ge degreeBound) (WithBot.coe_lt_coe.mp small)

/-- Opening the complete second-tree prefix fixes the switch query
reading at every position of the corresponding first-tree prefix.
Only the folded reading is covered by this identity. -/
theorem openedPrefixFixesFoldedQuery (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log firstRate secondRate low : ℕ) (sizes : low ≤ log)
    (independent : ∀ i < low, ¬ binarySpan x i (x i)) (message : ℕ → K)
    (opened : ∀ q < 2 ^ low, ∀ lane : Fin 16,
      (lanePolynomial x log (fun b => message (16 * b + lane.val))).eval
        (rowOffset x (log + secondRate) q) = 0)
    (first : ℕ) (inPrefix : first < 2 ^ (4 + low)) :
    (lanePolynomial x (4 + log) message).eval (rowOffset x (4 + log + firstRate) first) = 0 := by
  have laneKnown (lane : Fin 16) (b : ℕ) (hb : b < 2 ^ low) :
      message (16 * b + lane.val) = 0 := by
    apply prefixRowsDetermine x binary low independent (fun b => message (16 * b + lane.val)) _ b hb
    intro q hq
    have prefixPoint := rowOffsetWiden x low (log + secondRate) q (by omega) hq
    have truncate := lanePolynomialOnPrefix x binary low (log - low)
      (fun b => message (16 * b + lane.val)) (rowOffset x low q)
      (rowOffsetInSpan x binary low q)
    rw [Nat.add_sub_cancel' sizes] at truncate
    rw [← truncate, ← prefixPoint]
    exact opened q hq lane
  have fixed (word : ℕ) (hw : word < 2 ^ (4 + low)) : message word = 0 := by
    have within : word / 16 < 2 ^ low := by
      rw [Nat.div_lt_iff_lt_mul (by decide), pow_add] at *
      simpa only [Nat.mul_comm (2 ^ low) 16] using hw
    simpa only [Nat.div_add_mod] using laneKnown ⟨word % 16, by omega⟩ (word / 16) within
  have zero : lanePolynomial x (4 + low) message = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [fixed j (Finset.mem_range.mp hj), C_0, zero_mul]
  have prefixPoint := rowOffsetWiden x (4 + low) (4 + log + firstRate) first (by omega) inPrefix
  have limit : 4 + low + (log - low) = 4 + log := by omega
  have truncate := lanePolynomialOnPrefix x binary (4 + low) (log - low) message
    (rowOffset x (4 + low) first) (rowOffsetInSpan x binary (4 + low) first)
  rw [limit] at truncate
  rw [prefixPoint, truncate, zero, eval_zero]

private theorem stageFactorAtFirstTwo (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (d q lane : ℕ) (qSmall : q < 2) (laneSmall : lane < 2 ^ d)
    (pivot : normalizer x d ≠ 0) :
    stageFactor x d (rowOffset x (d + 1) (2 ^ d * q + lane)) =
      if q = 0 then 0 else 1 := by
  have zero := (subspaceZero x binary d _).mpr (rowOffsetInSpan x binary d lane)
  have laneZero : stageFactor x d (rowOffset x d lane) = 0 := by
    simp only [stageFactor, zero, zero_mul]
  have basisOne : stageFactor x d (x d) = 1 := mul_inv_cancel₀ pivot
  have pick : q = 0 ∨ q = 1 := by omega
  rcases pick with rfl | rfl
  · simpa only [Nat.mul_zero, Nat.zero_add, rowOffset, if_pos laneSmall, if_pos rfl] using
      laneZero
  · have high : ¬ 2 ^ d + lane < 2 ^ d := by omega
    rw [Nat.mul_one, rowOffset, if_neg high, Nat.add_sub_cancel_left,
      stageFactorAdd x binary, laneZero, basisOne]
    simp

private theorem lanePolynomialFirstTwoBlocks (x : ℕ → K) (d : ℕ) (f : ℕ → K)
    (point : K) :
    (lanePolynomial x (d + 1) f).eval point =
      ∑ j ∈ Finset.range (2 ^ d),
        (f j + stageFactor x d point * f (2 ^ d + j)) * (novel x d j).eval point := by
  simp only [lanePolynomial, eval_finsetSum, eval_mul, eval_C, pow_succ, Nat.mul_two]
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [novel, if_pos (Finset.mem_range.mp hj), novel, if_neg (by omega), Nat.add_sub_cancel_left]
  simp only [eval_mul, eval_C, stageFactor]
  ring

/-- The first two second-tree rows match the corresponding switch-query
readings individually. No other second-tree row is needed for this
linear relation. -/
theorem firstTwoRowFoldedQuery (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log firstRate secondRate : ℕ) (nonempty : 1 ≤ log)
    (pivotFirst : normalizer x 4 ≠ 0) (pivotSecond : normalizer x 0 ≠ 0)
    (message : ℕ → K) (q lane : ℕ) (qSmall : q < 2) (laneSmall : lane < 16) :
    (lanePolynomial x (4 + log) message).eval
        (rowOffset x (4 + log + firstRate) (16 * q + lane)) =
      ∑ j ∈ Finset.range 16,
        (lanePolynomial x log (fun b => message (16 * b + j))).eval
          (rowOffset x (log + secondRate) q) *
        (novel x 4 j).eval (rowOffset x 5 (16 * q + lane)) := by
  let point := rowOffset x 5 (16 * q + lane)
  let row := rowOffset x 1 q
  have validFirst : 16 * q + lane < 2 ^ 5 := by omega
  have firstPoint := rowOffsetWiden x 5 (4 + log + firstRate) _ (by omega) validFirst
  have secondPoint := rowOffsetWiden x 1 (log + secondRate) q (by omega) qSmall
  have firstWidth : 5 + (log - 1) = 4 + log := by omega
  have secondWidth : 1 + (log - 1) = log := by omega
  have firstTrim := lanePolynomialOnPrefix x binary 5 (log - 1) message point
    (rowOffsetInSpan x binary 5 _)
  have secondTrim (j : ℕ) := lanePolynomialOnPrefix x binary 1 (log - 1)
    (fun b => message (16 * b + j)) row (rowOffsetInSpan x binary 1 q)
  rw [firstWidth] at firstTrim
  simp only [secondWidth] at secondTrim
  rw [firstPoint, secondPoint, firstTrim, lanePolynomialFirstTwoBlocks]
  apply Finset.sum_congr rfl
  intro j _
  rw [secondTrim, lanePolynomialFirstTwoBlocks]
  have sameFactor : stageFactor x 4 point = stageFactor x 0 row := by
    have first : stageFactor x 4 point = (if q = 0 then 0 else 1) :=
      stageFactorAtFirstTwo x binary 4 q lane qSmall laneSmall pivotFirst
    rw [first]
    simpa only [pow_zero, Nat.one_mul, Nat.add_zero] using
      (stageFactorAtFirstTwo x binary 0 q 0 qSmall (by decide) pivotSecond).symm
  rw [pow_zero, Finset.sum_range_one, sameFactor, novelZero, eval_one, mul_one]
  simp only [Nat.reducePow, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  rfl

/-- On the modeled pad variations that fix the retained view, a switch
reading over either of the two individual opened prefix rows is zero. -/
theorem retainedFirstTwoRowFoldedQueryZero (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log firstRate secondRate occupied : ℕ) (nonempty : 1 ≤ log)
    (pivotFirst : normalizer x 4 ≠ 0) (pivotSecond : normalizer x 0 ≠ 0)
    (queries : Finset ℕ) (firstWeight finalWeight : Fin 16 → K) (pad : PadWords K)
    (fixed : pad ∈ LinearMap.ker
      (retainedPadView x log secondRate occupied queries firstWeight finalWeight))
    (q lane : ℕ) (qSmall : q < 2) (opened : q ∈ queries) (laneSmall : lane < 16) :
    (lanePolynomial x (4 + log) (fun w => foldedPadWord occupied firstWeight w pad)).eval
      (rowOffset x (4 + log + firstRate) (16 * q + lane)) = 0 := by
  rw [firstTwoRowFoldedQuery x binary log firstRate secondRate nonempty pivotFirst pivotSecond
    _ q lane qSmall laneSmall]
  apply Finset.sum_eq_zero
  intro j hj
  let index : Fin 16 := ⟨j, Finset.mem_range.mp hj⟩
  have rowZero : secondPadRow x log secondRate occupied firstWeight q pad index = 0 :=
    congrFun (congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp fixed))
      (⟨q, opened⟩ : ↥queries)) index
  rw [secondPadRowPolynomial] at rowZero
  exact mul_eq_zero.mpr (Or.inl rowZero)

/-- The individual prefix-row relation applies directly to the dense
clear-view coordinates, with the same weights as the switch batch. -/
theorem retainedFirstTwoClearQueryZero (x : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (wide : 9 ≤ tape.packedLog)
    (pivotFirst : normalizer x 4 ≠ 0) (pivotSecond : normalizer x 0 ≠ 0)
    (secondRate occupied : ℕ) (queries : Finset ℕ) (pad : PadWords K)
    (fixed : pad ∈ LinearMap.ker
      (retainedPadView x (tape.packedLog - 8) secondRate occupied queries
        (weights16 tape.challenge) (weights16 (fun j => tape.challenge (4 + j)))))
    (query : Fin tape.firstQueries.length) (q lane : ℕ) (qSmall : q < 2)
    (opened : q ∈ queries) (laneSmall : lane < 16)
    (position : (tape.firstQueries.get query).1 = 16 * q + lane) :
    (∑ i : Fin 16, weights16 tape.challenge i *
      tape.remainingPadView x occupied pad (.inr (.inr (.inl (query, i))))) = 0 := by
  have logs : tape.packedLog - 4 = 4 + (tape.packedLog - 8) := by omega
  rw [ClearTape.firstQueryPadFoldReading x tape binary, position, logs]
  exact retainedFirstTwoRowFoldedQueryZero x binary _ _ _ _ (by omega) pivotFirst pivotSecond
    queries _ _ pad fixed q lane qSmall opened laneSmall

/-- Parent positions reachable via one specified low bit. -/
def queryParents (queries : Finset ℕ) (bit : ℕ) : Finset ℕ :=
  (queries.filter fun i => i % 2 = bit).image (· / 2)

/-- Keep one child for each represented parent. -/
def queryRepresentatives (queries : Finset ℕ) : Finset ℕ :=
  queryParents queries 0 ∪ queryParents queries 1

/-- Only parents with both children have a second observation to carry. -/
def carriedQueries (queries : Finset ℕ) : Finset ℕ :=
  queryParents queries 0 ∩ queryParents queries 1

theorem carriedQueriesMem (queries : Finset ℕ) (parent : ℕ) :
    parent ∈ carriedQueries queries ↔ 2 * parent ∈ queries ∧ 2 * parent + 1 ∈ queries := by
  simp only [carriedQueries, queryParents, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨even, ⟨he, be⟩, pe⟩, ⟨odd, ⟨ho, bo⟩, po⟩⟩
    have eqEven : even = 2 * parent := by omega
    have eqOdd : odd = 2 * parent + 1 := by omega
    exact ⟨eqEven ▸ he, eqOdd ▸ ho⟩
  · rintro ⟨he, ho⟩
    exact ⟨⟨2 * parent, ⟨he, by omega⟩, by omega⟩,
      ⟨2 * parent + 1, ⟨ho, by omega⟩, by omega⟩⟩

theorem queryCountConserved (queries : Finset ℕ) :
    (queryRepresentatives queries).card + (carriedQueries queries).card = queries.card := by
  have rankCard (bit : ℕ) :
      (queryParents queries bit).card = (queries.filter fun i => i % 2 = bit).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    have lowA := (Finset.mem_filter.mp ha).2
    have lowB := (Finset.mem_filter.mp hb).2
    change a / 2 = b / 2 at eq
    omega
  rw [queryRepresentatives, carriedQueries, Finset.card_union_add_card_inter, rankCard, rankCard]
  have odd : (queries.filter (fun i => i % 2 = 1)) = queries.filter (fun i => ¬ i % 2 = 0) := by
    ext i
    have bit : i % 2 = 1 ↔ ¬ i % 2 = 0 := by omega
    simp only [Finset.mem_filter, bit]
  rw [odd, Finset.card_filter_add_card_filter_not]

/-- A row carried through `depth` folds accounts for a complete group of
`2^depth` original queries. -/
def carryThrough (queries : Finset ℕ) (depth : ℕ) : Finset ℕ :=
  Nat.iterate carriedQueries depth queries

theorem carryThroughCard (queries : Finset ℕ) (depth : ℕ) :
    2 ^ depth * (carryThrough queries depth).card ≤ queries.card := by
  induction depth with
  | zero => simp [carryThrough]
  | succ depth ih =>
    have conserve := queryCountConserved (carryThrough queries depth)
    have subset : carriedQueries (carryThrough queries depth) ⊆
        queryRepresentatives (carryThrough queries depth) := fun _ hi =>
      Finset.mem_union_left _ (Finset.mem_inter.mp hi).1
    have half : 2 * (carriedQueries (carryThrough queries depth)).card ≤
        (carryThrough queries depth).card := by
      have le := Finset.card_le_card subset
      omega
    rw [carryThrough, Function.iterate_succ_apply', pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left (2 ^ depth) half).trans ih

#print axioms novelLowFactor
#print axioms subspaceQuotient
#print axioms groupedReadAtParent
#print axioms quotientParentInjective
#print axioms groupedPrefixSurjective
#print axioms groupedReadSplit
#print axioms groupedCarryValues
#print axioms groupedPairKernel
#print axioms siblingPoints
#print axioms foldedFirstQueryGrouped
#print axioms groupedTapeCarry
#print axioms lanePolynomialOnPrefix
#print axioms prefixRowsDetermine
#print axioms openedPrefixFixesFoldedQuery
#print axioms firstTwoRowFoldedQuery
#print axioms retainedFirstTwoRowFoldedQueryZero
#print axioms retainedFirstTwoClearQueryZero
#print axioms openLanesRank
#print axioms retainedPadOpenLanesRank
#print axioms queryCountConserved
#print axioms carryThroughCard

end Hinoki.SecondTreeHiding
