import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Second-tree hiding for fixed BEEP pad placement

This file checks the coefficient-space part of the closed-row argument.
It models the recurrence in `NovelBasis`, the prefix of 88 coefficients
in the fixed placement, and interpolation at a closed second-tree row.
-/

namespace Hinoki.SecondTreeHiding

open Polynomial

variable {K : Type*} [Field K]

/-- The subspace basis recursion used before normalizing each factor. -/
noncomputable def subspacePoly (x : ℕ → K) : ℕ → Polynomial K
  | 0 => X
  | i + 1 =>
    let p := subspacePoly x i
    p * (p + C (p.eval (x i)))

/-- The scalar by which the subspace polynomial is normalized. -/
noncomputable def normalizer (x : ℕ → K) (i : ℕ) : K :=
  (subspacePoly x i).eval (x i)

/-- The binary span of the first `n` points. -/
def binarySpan (x : ℕ → K) : ℕ → K → Prop
  | 0, t => t = 0
  | i + 1, t => binarySpan x i t ∨ binarySpan x i (t + x i)

/-- Each step doubles the degree. -/
theorem subspaceDegree (x : ℕ → K) (i : ℕ) :
    (subspacePoly x i).degree = (2 ^ i : ℕ) := by
  induction i with
  | zero => simp [subspacePoly]
  | succ i ih =>
    rw [subspacePoly, degree_mul, degree_add_eq_left_of_degree_lt, ih, pow_succ]
    · norm_cast
      omega
    · exact degree_C_le.trans_lt (by rw [ih]; exact_mod_cast pow_pos (by decide : 0 < (2 : ℕ)) i)

/-- The subspace polynomial acts additively in characteristic two. -/
theorem subspaceAdd (x : ℕ → K) (binary : ∀ a : K, a + a = 0) (i : ℕ) (u v : K) :
    (subspacePoly x i).eval (u + v) =
      (subspacePoly x i).eval u + (subspacePoly x i).eval v := by
  induction i with
  | zero => simp [subspacePoly]
  | succ i ih =>
    simp only [subspacePoly, eval_mul, eval_add, eval_C, ih]
    let a := (subspacePoly x i).eval u
    let b := (subspacePoly x i).eval v
    let c := normalizer x i
    change (a + b) * (a + b + c) = a * (a + c) + b * (b + c)
    calc
      _ = a * (a + c) + b * (b + c) + (a * b + a * b) := by ring
      _ = _ := by rw [binary, add_zero]

/-- Roots of the subspace polynomial are exactly the binary span. -/
theorem subspaceZero (x : ℕ → K) (binary : ∀ a : K, a + a = 0) (i : ℕ) (t : K) :
    (subspacePoly x i).eval t = 0 ↔ binarySpan x i t := by
  induction i generalizing t with
  | zero => simp [subspacePoly, binarySpan]
  | succ i ih =>
    simp only [subspacePoly, eval_mul, eval_add, eval_C, mul_eq_zero, binarySpan]
    rw [← subspaceAdd x binary, ih t, ih (t + x i)]

/-- Points outside the previous binary span give nonzero normalizers. -/
theorem normalizerNonzero (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (independent : ∀ i, ¬ binarySpan x i (x i)) (i : ℕ) : normalizer x i ≠ 0 :=
  fun zero => independent i ((subspaceZero x binary i (x i)).mp zero)

/-- The basis entries in the same lower-half/upper-half order as `NovelBasis::at`. -/
noncomputable def novel (x : ℕ → K) : ℕ → ℕ → Polynomial K
  | 0, _ => 1
  | i + 1, j =>
    if j < 2 ^ i then novel x i j
    else novel x i (j - 2 ^ i) * (C (normalizer x i)⁻¹ * subspacePoly x i)

/-- Entry `j` has degree `j` for every in-range entry. -/
theorem novelDegree (x : ℕ → K) (nonzero : ∀ i, normalizer x i ≠ 0)
    (i j : ℕ) (hj : j < 2 ^ i) : (novel x i j).degree = (j : WithBot ℕ) := by
  induction i generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [novel, this]
  | succ i ih =>
    rw [novel]
    split_ifs with h
    · exact ih j h
    · have low : j - 2 ^ i < 2 ^ i := by
        rw [pow_succ] at hj
        omega
      rw [degree_mul, ih _ low, degree_C_mul (inv_ne_zero (nonzero i)), subspaceDegree]
      norm_cast
      omega

/-- A degree-triangular family spans all polynomials below its prefix length. -/
theorem degreePrefixSpan {b : ℕ → Polynomial K} (m : ℕ)
    (degrees : ∀ j < m, (b j).degree = (j : WithBot ℕ)) (p : Polynomial K)
    (small : p.degree < (m : WithBot ℕ)) :
    p ∈ Submodule.span K (b '' Set.Iio m) := by
  induction m generalizing p with
  | zero =>
    have hz : p = 0 := by
      ext k
      simpa using (degree_lt_iff_coeff_zero p 0).mp small k (Nat.zero_le k)
    rw [hz]
    exact Submodule.zero_mem _
  | succ m ih =>
    by_cases lower : p.degree < (m : WithBot ℕ)
    · apply Submodule.span_mono _ (ih (fun j hj => degrees j (by omega)) p lower)
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · have deg : p.degree = (m : WithBot ℕ) := by
        apply le_antisymm _ (le_of_not_gt lower)
        cases hd : p.degree with
        | bot => exact bot_le
        | coe n =>
          have hn : n < m + 1 := WithBot.coe_lt_coe.mp (hd ▸ small)
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hn)
      have db : (b m).degree = (m : WithBot ℕ) := degrees m (by omega)
      have coeffB : (b m).coeff m ≠ 0 := by
        have bn : b m ≠ 0 := by
          intro zero
          rw [zero, degree_zero] at db
          exact WithBot.bot_ne_coe db
        have nm : (b m).natDegree = m :=
          WithBot.coe_injective ((degree_eq_natDegree bn).symm.trans db)
        have eq : (b m).coeff m = (b m).coeff (b m).natDegree := congrArg (b m).coeff nm.symm
        rw [eq, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr bn
      let a := p.coeff m / (b m).coeff m
      let q := p - C a * b m
      have dq : q.degree < (m : WithBot ℕ) := by
        apply (degree_lt_iff_coeff_zero q m).2
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | lt
        · simp [q, a, div_mul_cancel₀ _ coeffB]
        · have jp : p.degree < (j : WithBot ℕ) := by rw [deg]; exact_mod_cast lt
          have jb : (b m).degree < (j : WithBot ℕ) := by rw [db]; exact_mod_cast lt
          simp [q, coeff_eq_zero_of_degree_lt jp, coeff_eq_zero_of_degree_lt jb]
      have hq : q ∈ Submodule.span K (b '' Set.Iio (m + 1)) := by
        apply Submodule.span_mono _ (ih (fun j hj => degrees j (by omega)) q dq)
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have hb : b m ∈ Submodule.span K (b '' Set.Iio (m + 1)) :=
        Submodule.subset_span ⟨m, Nat.lt_succ_self m, rfl⟩
      have hs := Submodule.add_mem _ hq (Submodule.smul_mem _ a hb)
      simpa [q, smul_eq_C_mul] using hs

/-- A closed row can take any value while the opened rows remain fixed.
For the 88-word prefix every required polynomial lies in the actual order
of novel-basis entries defined above. -/
theorem closedRowInterpolation (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (independent : ∀ i, ¬ binarySpan x i (x i))
    (queries : Finset K) (room : queries.card < 88)
    (closed : K) (unopened : closed ∉ queries) (value : K) :
    ∃ p : Polynomial K, p ∈ Submodule.span K (novel x 7 '' Set.Iio 88) ∧
      (∀ q ∈ queries, p.eval q = 0) ∧ p.eval closed = value := by
  let nodal := Lagrange.nodal queries _root_.id
  have hn : nodal.eval closed ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun q hq eq => unopened (eq.symm ▸ hq)
  let p := C (value / nodal.eval closed) * nodal
  refine ⟨p, ?_, ?_, ?_⟩
  · apply degreePrefixSpan
    · intro j hj
      exact novelDegree x (normalizerNonzero x binary independent) 7 j (by omega)
    · change (C (value / nodal.eval closed) * nodal).degree < _
      rw [degree_mul]
      have h : (C (value / nodal.eval closed)).degree + nodal.degree ≤ nodal.degree :=
        (add_le_add (degree_C_le (a := value / nodal.eval closed)) le_rfl).trans_eq (zero_add _)
      calc
        _ ≤ nodal.degree := h
        _ = (queries.card : WithBot ℕ) := Lagrange.degree_nodal
        _ < _ := WithBot.coe_lt_coe.mpr room
  · intro q hq
    have hz : nodal.eval q = 0 := Lagrange.eval_nodal_at_node (v := _root_.id) hq
    simp [p, hz]
  · simp [p, div_mul_cancel₀ _ hn]

/-- Each direction in the kernel of the final fold can be lifted to a
closed second-tree row while holding every opened second-tree row and the
whole folded polynomial fixed. This is a statement in coefficient space. -/
theorem fixedFinalFold (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (independent : ∀ i, ¬ binarySpan x i (x i))
    (queries : Finset K) (room : queries.card < 88)
    (closed : K) (unopened : closed ∉ queries)
    (foldWeight direction : Fin 16 → K) (zeroFold : ∑ i, foldWeight i * direction i = 0) :
    ∃ lanes : Fin 16 → Polynomial K,
      (∀ i, lanes i ∈ Submodule.span K (novel x 7 '' Set.Iio 88)) ∧
      (∀ q ∈ queries, ∀ i, (lanes i).eval q = 0) ∧
      (∀ i, (lanes i).eval closed = direction i) ∧
      (∑ i, C (foldWeight i) * lanes i) = 0 := by
  obtain ⟨p, hp, openedZero, closedOne⟩ :=
    closedRowInterpolation x binary independent queries room closed unopened 1
  refine ⟨fun i => C (direction i) * p, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [smul_eq_C_mul] using Submodule.smul_mem _ (direction i) hp
  · intro q hq i
    simp [openedZero q hq]
  · intro i
    simp [closedOne]
  · calc
      _ = (∑ i, C (foldWeight i * direction i)) * p := by
        simp only [map_mul, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [← map_sum, zeroFold, map_zero, zero_mul]

/-- For the 28-query budget the 88-word prefix admits 59 shifted pairs
per direction of the final fold's kernel. Both columns vanish at the
opened rows, and their evaluations at any closed row differ by its
coordinate multiplier. -/
theorem pairedPrefix (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (independent : ∀ i, ¬ binarySpan x i (x i)) (queries : Finset K)
    (budget : queries.card ≤ 28) (j : Fin 59) :
    let lo := Lagrange.nodal queries _root_.id * X ^ j.val
    let hi := X * lo
    lo ∈ Submodule.span K (novel x 7 '' Set.Iio 88) ∧
    hi ∈ Submodule.span K (novel x 7 '' Set.Iio 88) ∧
    (∀ q ∈ queries, lo.eval q = 0 ∧ hi.eval q = 0) ∧
    ∀ t, hi.eval t = t * lo.eval t := by
  dsimp only
  have degrees := fun i (h : i < 88) =>
    novelDegree x (normalizerNonzero x binary independent) 7 i (by omega)
  refine ⟨degreePrefixSpan 88 degrees _ ?_, degreePrefixSpan 88 degrees _ ?_, ?_, ?_⟩
  · rw [degree_mul, Lagrange.degree_nodal, degree_X_pow]
    norm_cast
    omega
  · rw [degree_mul, degree_X, degree_mul, Lagrange.degree_nodal, degree_X_pow]
    norm_cast
    omega
  · intro q hq
    have hz : (Lagrange.nodal queries _root_.id).eval q = 0 :=
      Lagrange.eval_nodal_at_node (v := _root_.id) hq
    simp [hz]
  · intro t
    simp

/-- The second fold on one 16-lane row. -/
def foldLinear (weight : Fin 16 → K) : (Fin 16 → K) →ₗ[K] K where
  toFun row := ∑ i, weight i * row i
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    change (∑ i, weight i * (c * a i)) = c * ∑ i, weight i * a i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- A normalized fold leaves exactly 15 directions with its final value fixed. -/
theorem foldKernelRank (weight : Fin 16 → K) (sumOne : ∑ i, weight i = 1) :
    Module.finrank K (LinearMap.ker (foldLinear weight)) = 15 := by
  have onto : Function.Surjective (foldLinear weight) := by
    intro value
    refine ⟨fun _ => value, ?_⟩
    change ∑ i, weight i * value = value
    rw [← Finset.sum_mul, sumOne, one_mul]
  have ranks := LinearMap.finrank_range_add_finrank_ker (foldLinear weight)
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at ranks
  omega

section PadLift

/-- The home of copy `i` occupies one of the first 15 words in its group.
The first 80 groups are reserved in the 16-by-16 geometry. -/
def home (i : ℕ) : ℕ := 1280 + (i / 15) * 16 + i % 15

/-- Read a copy at its original slot in the 12-block pad region.
Blocks 0 through 4 are the reserve; their non-pivot words may stay fixed. -/
def homeVariation (copies : ℕ → K) (block lane : ℕ) (j : Fin 15) : K :=
  if block < 5 then 0 else copies ((16 * block + lane - 80) * 15 + j.val)

/-- The address arithmetic used by the home-group lift. -/
theorem homeAddress (block lane : ℕ) (j : Fin 15) (reserved : 5 ≤ block) :
    home ((16 * block + lane - 80) * 15 + j.val) = 256 * block + 16 * lane + j.val := by
  have hj := j.isLt
  unfold home
  omega

/-- Change the lane-shared copies according to the desired coefficients.
Keep all suffix block pads fixed. -/
def copyVariation (target : ℕ → ℕ → K) (i : ℕ) : K :=
  if i < 1216 then target (12 + i / 16) (i % 16) else 0

/-- Model the first-fold output of the constructed pad variation.
In the pad region the last word of each group solves for its desired output
after the copied homes have been set. -/
def padLift (weight : Fin 16 → K) (target : ℕ → ℕ → K) (block lane : ℕ) : K :=
  let copies := copyVariation target
  if block < 12 then
    let known := ∑ j : Fin 15, weight j.castSucc * homeVariation copies block lane j
    let pivot := (target block lane - known) / weight 15
    known + weight 15 * pivot
  else
    let copy := if block < 88 then 16 * (block - 12) + lane else 1216 + (block - 88)
    ∑ j, weight j * copies copy

/-- Every variation of the first 88 folded coefficients has a pad lift.
All later coefficients stay fixed. The first-fold weights must sum to one,
and the weight of the last word in each pad group must be nonzero. -/
theorem padLiftPrefix (weight : Fin 16 → K) (sumOne : ∑ j, weight j = 1)
    (pivot : weight 15 ≠ 0) (target : ℕ → ℕ → K) (block lane : ℕ) (inLane : lane < 16) :
    padLift weight target block lane = if block < 88 then target block lane else 0 := by
  by_cases pads : block < 12
  · have front : block < 88 := by omega
    simp only [padLift, if_pos pads, if_pos front]
    rw [mul_comm (weight 15), div_mul_cancel₀ _ pivot]
    abel
  · rw [padLift, if_neg pads, ← Finset.sum_mul, sumOne, one_mul]
    by_cases front : block < 88
    · have copy : 16 * (block - 12) + lane < 1216 := by omega
      have b : 12 + (16 * (block - 12) + lane) / 16 = block := by omega
      have i : (16 * (block - 12) + lane) % 16 = lane := by omega
      simp only [if_pos front, copyVariation, if_pos copy, b, i]
    · have copy : ¬ 1216 + (block - 88) < 1216 := by omega
      simp [front, copyVariation, copy]

/-- Convert a polynomial in the prefix span to its vector of physical
column coefficients. -/
theorem prefixCoefficients (x : ℕ → K) (p : Polynomial K)
    (inSpan : p ∈ Submodule.span K (novel x 7 '' Set.Iio 88)) :
    ∃ coefficients : Fin 88 → K,
      (∑ b : Fin 88, C (coefficients b) * novel x 7 b.val) = p := by
  let bv : Fin 88 → Polynomial K := fun i => novel x 7 i.val
  have indexed : Set.range bv = novel x 7 '' Set.Iio 88 := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← indexed] at inSpan
  obtain ⟨coefficients, h⟩ := (Submodule.mem_span_range_iff_exists_fun (R := K)).mp inSpan
  exact ⟨coefficients, by simpa [bv, smul_eq_C_mul] using h⟩

/-- Compose the interpolation and first-fold lift in the 16-by-16 placement
model. Every direction preserving the final fold can be realized by a pad
variation that also fixes the opened second-tree rows and the suffix. -/
theorem closedRowPadLift (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (independent : ∀ i, ¬ binarySpan x i (x i))
    (queries : Finset K) (room : queries.card < 88)
    (closed : K) (unopened : closed ∉ queries)
    (firstWeight foldWeight direction : Fin 16 → K)
    (sumOne : ∑ j, firstWeight j = 1) (pivot : firstWeight 15 ≠ 0)
    (zeroFold : ∑ i, foldWeight i * direction i = 0) :
    ∃ target : ℕ → ℕ → K,
      let lanes := fun i : Fin 16 =>
        ∑ b : Fin 88, C (padLift firstWeight target b.val i.val) * novel x 7 b.val
      (∀ q ∈ queries, ∀ i, (lanes i).eval q = 0) ∧
      (∀ i, (lanes i).eval closed = direction i) ∧
      (∑ i, C (foldWeight i) * lanes i) = 0 ∧
      ∀ b ≥ 88, ∀ i : Fin 16, padLift firstWeight target b i.val = 0 := by
  obtain ⟨lanes, span, openedZero, evaluates, foldedZero⟩ :=
    fixedFinalFold x binary independent queries room closed unopened foldWeight direction zeroFold
  choose coefficients representation using fun i => prefixCoefficients x (lanes i) (span i)
  let target (b i : ℕ) :=
    if hb : b < 88 then if hi : i < 16 then coefficients ⟨i, hi⟩ ⟨b, hb⟩ else 0 else 0
  have reconstruct (i : Fin 16) :
      (∑ b : Fin 88, C (padLift firstWeight target b.val i.val) * novel x 7 b.val) = lanes i := by
    rw [← representation i]
    apply Finset.sum_congr rfl
    intro b _
    rw [padLiftPrefix firstWeight sumOne pivot target b.val i.val i.isLt, if_pos b.isLt]
    simp [target, b.isLt, i.isLt]
  refine ⟨target, ?_⟩
  dsimp only
  simp only [reconstruct]
  refine ⟨openedZero, evaluates, foldedZero, ?_⟩
  intro b suffix i
  rw [padLiftPrefix firstWeight sumOne pivot target b i.val i.isLt, if_neg (not_lt.mpr suffix)]

end PadLift

section FixedTape

open LinearMap Module

variable {P V W : Type*}
variable [AddCommGroup P] [Module K P] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- Every nonempty linear fibre is a translate of the kernel. -/
def translateFibre (view : P →ₗ[K] V) (origin : P) :
    {pad : P // view pad = view origin} ≃ ker view where
  toFun pad := ⟨pad.val - origin, mem_ker.mpr (by rw [map_sub, pad.property, sub_self])⟩
  invFun pad := ⟨pad.val + origin, by rw [map_add, mem_ker.mp pad.property, zero_add]⟩
  left_inv pad := Subtype.ext (sub_add_cancel _ _)
  right_inv pad := Subtype.ext (add_sub_cancel_right _ _)

/-- Conditioning on the full clear linear view preserves a uniform choice
of a pad variation from its kernel. A specified leaf value is a fibre of the
leaf map restricted to this kernel. -/
def translateClosedFibre (view : P →ₗ[K] V) (leaf : P →ₗ[K] W) (origin : P) (guess : W) :
    {pad : P // view pad = view origin ∧ leaf pad = guess} ≃
      {pad : ker view // leaf pad.val = guess - leaf origin} where
  toFun pad := ⟨⟨pad.val - origin, mem_ker.mpr (by rw [map_sub, pad.property.1, sub_self])⟩,
    by change leaf (pad.val - origin) = _; rw [map_sub, pad.property.2]⟩
  invFun pad := ⟨pad.val.val + origin, by
    constructor
    · rw [map_add, mem_ker.mp pad.val.property, zero_add]
    · rw [map_add, pad.property, sub_add_cancel]⟩
  left_inv pad := Subtype.ext (sub_add_cancel _ _)
  right_inv pad := Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))

/-- If a linear map has rank at least `d`, a uniform input hits a single
output with probability at most one over the field size to the power `d`.
The inequality is stated as integer cardinalities. -/
theorem fibreBound [Fintype K] [Fintype P] [DecidableEq W]
    (map : P →ₗ[K] W) (target : W) (d : ℕ) (rank : d ≤ finrank K (range map)) :
    Fintype.card {p : P // map p = target} * (Fintype.card K) ^ d ≤ Fintype.card P := by
  classical
  by_cases hit : ∃ p, map p = target
  · obtain ⟨p, hp⟩ := hit
    subst target
    rw [Fintype.card_congr (translateFibre map p),
      Module.card_eq_pow_finrank (K := K) (V := ker map),
      Module.card_eq_pow_finrank (K := K) (V := P), ← pow_add]
    apply Nat.pow_le_pow_right (Fintype.card_pos (α := K))
    have hr := map.finrank_range_add_finrank_ker
    omega
  · letI : IsEmpty {p : P // map p = target} := ⟨fun p => hit ⟨p.val, p.property⟩⟩
    simp

/-- Two certified independent pad directions in the closed row give the
fixed-view guessing bound used in the unsalted-leaf hybrid. -/
theorem closedFibreBound [Fintype K] [Fintype P] [DecidableEq V] [DecidableEq W]
    (view : P →ₗ[K] V) (leaf : P →ₗ[K] W) (origin : P) (guess : W)
    (rank : 2 ≤ finrank K (range (leaf.domRestrict (ker view)))) :
    Fintype.card {p : P // view p = view origin ∧ leaf p = guess} * (Fintype.card K) ^ 2 ≤
      Fintype.card {p : P // view p = view origin} := by
  classical
  letI : Fintype (ker view) := Fintype.ofFinite _
  rw [Fintype.card_congr (translateClosedFibre view leaf origin guess),
    Fintype.card_congr (translateFibre view origin)]
  exact fibreBound (leaf.domRestrict (ker view)) (guess - leaf origin) 2 rank

/-- A pad translation hitsAt clear views for two witnesses when their
difference belongs to the image of the pad map. -/
theorem equalClearFibre [Fintype P] [DecidableEq V] (view : P →ₗ[K] V)
    (left right transcript : V) (covered : left - right ∈ range view) :
    Fintype.card {p : P // view p + left = transcript} =
      Fintype.card {p : P // view p + right = transcript} := by
  obtain ⟨delta, hd⟩ := covered
  apply Fintype.card_congr
  refine
    { toFun := fun p => ⟨p.val + delta, ?_⟩
      invFun := fun p => ⟨p.val - delta, ?_⟩
      left_inv := fun p => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun p => Subtype.ext (sub_add_cancel _ _) }
  · rw [map_add, hd]
    calc
      view p.val + (left - right) + right = view p.val + left := by abel
      _ = _ := p.property
  · rw [map_sub, hd]
    calc
      view p.val - (left - right) + left = view p.val + right := by abel
      _ = _ := p.property

/-- Changes of the second observation while holding the first observation fixed. -/
abbrev residual {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (a : P →ₗ[K] A) (b : P →ₗ[K] B) := range (b.domRestrict (ker a))

/-- The extra rank from observing the second map is its rank on the first kernel. -/
theorem rankIncrement [FiniteDimensional K P] (view : P →ₗ[K] V) (leaf : P →ₗ[K] W) :
    finrank K (range (view.prod leaf)) =
      finrank K (range view) + finrank K (residual view leaf) := by
  have joint := finrank_range_add_finrank_ker (view.prod leaf)
  rw [ker_prod] at joint
  have clear := finrank_range_add_finrank_ker view
  have restricted := finrank_range_add_finrank_ker (leaf.domRestrict (ker view))
  rw [← Submodule.finrank_map_subtype_eq (ker view) _, ker_domRestrict,
    Submodule.map_comap_subtype] at restricted
  unfold residual
  omega

/-- Rank accounting when the clear view includes additional observations. -/
theorem additionalCost [FiniteDimensional K P] {U : Type*} [AddCommGroup U] [Module K U]
    (view : P →ₗ[K] V) (leaf : P →ₗ[K] W) (more : P →ₗ[K] U) :
    finrank K (residual (view.prod more) leaf) + finrank K (residual view more) =
    finrank K (residual view leaf) + finrank K (residual (view.prod leaf) more) := by
  have swap : finrank K (range ((view.prod more).prod leaf)) =
      finrank K (range ((view.prod leaf).prod more)) := by
    have a := finrank_range_add_finrank_ker ((view.prod more).prod leaf)
    have b := finrank_range_add_finrank_ker ((view.prod leaf).prod more)
    rw [ker_prod, ker_prod] at a b
    rw [inf_right_comm] at a
    omega
  rw [rankIncrement, rankIncrement, rankIncrement (view.prod leaf), rankIncrement] at swap
  omega

/-- The two projected matrices give one sufficient rank certificate for
all closed rows on a fixed tape. The row-specific premises are the known
base rank and the evaluation identity for the paired columns. -/
theorem pairedCertificate [FiniteDimensional K P] {U C : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (rows : P →ₗ[K] V) (other : P →ₗ[K] U) (leaf : P →ₗ[K] W) (t : K)
    (lo hi : C →ₗ[K] P) (silent : ∀ c, rows (lo c) = 0 ∧ rows (hi c) = 0)
    (shift : ∀ c, leaf (hi c) = t • leaf (lo c))
    (base : 15 ≤ finrank K (residual rows leaf))
    (budget : finrank K (residual rows other) + finrank K (range (other.comp lo)) ≤
      finrank K (range ((other.comp lo).prod (other.comp hi))) + 13) :
    2 ≤ finrank K (residual (rows.prod other) leaf) := by
  have sub : residual (other.comp lo) (other.comp hi) ≤ residual (rows.prod leaf) other := by
    rintro _ ⟨c, rfl⟩
    have z : other (lo c.val) = 0 := mem_ker.mp c.property
    refine ⟨⟨hi c.val - t • lo c.val, mem_ker.mpr (Prod.ext ?_ ?_)⟩, ?_⟩
    · simp [(silent _).1, (silent _).2]
    · simp [shift]
    · change other (hi c.val - t • lo c.val) = other (hi c.val)
      rw [map_sub, map_smul, z, smul_zero, sub_zero]
  have span := Submodule.finrank_mono sub
  rw [rankIncrement] at budget
  have cost := additionalCost rows leaf other
  omega

/-- A checked tape with 15 base directions and the paired rank budget has
the two-field-word fibre bound for each closed second-tree row. -/
theorem certifiedClosedFibre [Fintype K] [Fintype P] [DecidableEq V] [DecidableEq W]
    {U C : Type*} [AddCommGroup U] [Module K U] [DecidableEq U]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (rows : P →ₗ[K] V) (other : P →ₗ[K] U) (leaf : P →ₗ[K] W) (t : K)
    (lo hi : C →ₗ[K] P) (silent : ∀ c, rows (lo c) = 0 ∧ rows (hi c) = 0)
    (shift : ∀ c, leaf (hi c) = t • leaf (lo c))
    (base : 15 ≤ finrank K (residual rows leaf))
    (budget : finrank K (residual rows other) + finrank K (range (other.comp lo)) ≤
      finrank K (range ((other.comp lo).prod (other.comp hi))) + 13)
    (origin : P) (guess : W) :
    Fintype.card {p : P // (rows.prod other) p = (rows.prod other) origin ∧ leaf p = guess} *
        (Fintype.card K) ^ 2 ≤
      Fintype.card {p : P // (rows.prod other) p = (rows.prod other) origin} :=
  closedFibreBound (rows.prod other) leaf origin guess
    (pairedCertificate rows other leaf t lo hi silent shift base budget)

/-- Union bound for row-value queries fixed given the clear view. Each
specified row may use a different leaf map. The oracle hybrid must separately
justify fixing the queries along a simulator execution. -/
theorem queryListBound [Fintype K] [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq W]
    (view : P →ₗ[K] V) (origin : P) {q : ℕ}
    (leaf : Fin q → P →ₗ[K] W) (value : Fin q → W)
    (rank : ∀ i, 2 ≤ finrank K (range ((leaf i).domRestrict (ker view)))) :
    let hitsAt := fun i => (Finset.univ : Finset {p : P // view p = view origin}).filter
      fun pad => leaf i pad.val = value i
    (Finset.univ.biUnion hitsAt).card * (Fintype.card K) ^ 2 ≤
      q * Fintype.card {p : P // view p = view origin} := by
  classical
  intro hitsAt
  have hits (i : Fin q) : (hitsAt i).card * (Fintype.card K) ^ 2 ≤
      Fintype.card {p : P // view p = view origin} := by
    have eqv : ↥(hitsAt i) ≃ {p : P // view p = view origin ∧ leaf i p = value i} :=
      { toFun := fun p => ⟨p.val.val, p.val.property, (Finset.mem_filter.mp p.property).2⟩
        invFun := fun p => ⟨⟨p.val, p.property.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, p.property.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe (hitsAt i), Fintype.card_congr eqv]
    exact closedFibreBound view (leaf i) origin (value i) (rank i)
  calc
    _ ≤ (∑ i, (hitsAt i).card) * (Fintype.card K) ^ 2 :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i, (hitsAt i).card * (Fintype.card K) ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ _ : Fin q, Fintype.card {p : P // view p = view origin} :=
      Finset.sum_le_sum (fun i _ => hits i)
    _ = _ := by simp

end FixedTape

#print axioms normalizerNonzero
#print axioms novelDegree
#print axioms degreePrefixSpan
#print axioms closedRowInterpolation
#print axioms fixedFinalFold
#print axioms foldKernelRank
#print axioms pairedPrefix
#print axioms homeAddress
#print axioms padLiftPrefix
#print axioms closedRowPadLift
#print axioms closedFibreBound
#print axioms equalClearFibre
#print axioms pairedCertificate
#print axioms certifiedClosedFibre
#print axioms queryListBound

end Hinoki.SecondTreeHiding
