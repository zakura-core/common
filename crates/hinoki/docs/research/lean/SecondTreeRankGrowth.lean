import SecondTreeHiding
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Finset

/-!
# Rank growth at a fresh field point

The leading terms of a pair of novel-basis evaluations can certify a
nonzero determinant on two directions in the current kernel. The root
bound counts exceptions for a fixed earlier observation map.
-/

namespace Hinoki.SecondTreeHiding

open Polynomial Finset LinearMap Module

variable {K : Type*} [Field K]

theorem subspaceMonic (x : ℕ → K) (n : ℕ) : (subspacePoly x n).Monic := by
  induction n with
  | zero => exact monic_X
  | succ n ih =>
    rw [subspacePoly]
    apply ih.mul (ih.add_of_left _)
    apply degree_C_le.trans_lt
    rw [subspaceDegree]
    exact_mod_cast pow_pos (by decide : 0 < (2 : ℕ)) n

/-- Product of normalizers at the set bits in an index, with bit zero
starting at basis coordinate `offset`. -/
noncomputable def leadingDen (x : ℕ → K) (offset : ℕ) : ℕ → ℕ → K
  | 0, _ => 1
  | n + 1, j =>
    if j < 2 ^ n then leadingDen x offset n j
    else leadingDen x offset n (j - 2 ^ n) * normalizer x (offset + n)

theorem leadingDenNonzero (x : ℕ → K) (offset n j : ℕ)
    (nonzero : ∀ i < n, normalizer x (offset + i) ≠ 0) :
    leadingDen x offset n j ≠ 0 := by
  induction n generalizing j with
  | zero => simp [leadingDen]
  | succ n ih =>
    rw [leadingDen]
    have lower (j : ℕ) := ih j (fun i hi => nonzero i (Nat.lt_succ_of_lt hi))
    split_ifs
    · exact lower _
    · exact mul_ne_zero (lower _) (nonzero n (Nat.lt_succ_self n))

/-- The leading coefficient of a novel basis entry is the reciprocal of
the product of its selected normalizers. -/
theorem novelLeading (x : ℕ → K) (n j : ℕ) :
    (novel x n j).leadingCoeff = (leadingDen x 0 n j)⁻¹ := by
  induction n generalizing j with
  | zero => simp [novel, leadingDen]
  | succ n ih =>
    rw [novel, leadingDen]
    split_ifs
    · exact ih _
    · simp only [leadingCoeff_mul, leadingCoeff_C, (subspaceMonic x n).leadingCoeff,
        mul_one, ih, Nat.zero_add]
      rw [mul_inv_rev, mul_comm]

/-- Splitting an index at a fixed low-bit width splits its normalizer
product. The high part uses the same bits at an offset. -/
theorem leadingDenSplit (x : ℕ → K) (offset k n j lane : ℕ) (inLane : lane < 2 ^ k)
    (inHigh : j < 2 ^ n) :
    leadingDen x offset (k + n) (2 ^ k * j + lane) =
      leadingDen x offset k lane * leadingDen x (offset + k) n j := by
  induction n generalizing j with
  | zero =>
    have h : j = 0 := by simpa using inHigh
    simp [h, leadingDen]
  | succ n ih =>
    have split : 2 ^ k * j + lane < 2 ^ (k + n) ↔ j < 2 ^ n := by
      rw [pow_add]
      constructor
      · intro ht
        by_contra! h
        have le := Nat.mul_le_mul_left (2 ^ k) h
        omega
      · intro h
        calc
          _ < 2 ^ k * (j + 1) := by rw [Nat.mul_add, mul_one]; omega
          _ ≤ _ := Nat.mul_le_mul_left (2 ^ k) h
    rw [Nat.add_succ, leadingDen, leadingDen]
    by_cases h : j < 2 ^ n
    · rw [if_pos (split.mpr h), if_pos h, ih j h]
    · have smaller : j - 2 ^ n < 2 ^ n := by rw [pow_succ] at inHigh; omega
      have le := Nat.mul_le_mul_left (2 ^ k) (Nat.le_of_not_gt h)
      have difference :
          2 ^ k * j + lane - 2 ^ (k + n) = 2 ^ k * (j - 2 ^ n) + lane := by
        rw [pow_add, Nat.mul_sub_left_distrib]
        omega
      rw [if_neg (fun h' => h (split.mp h')), if_neg h, difference, ih _ smaller,
        Nat.add_assoc offset k n, mul_assoc]

theorem leadingDenEven (x : ℕ → K) (offset n j : ℕ) (hj : j < 2 ^ n) :
    leadingDen x offset (n + 1) (2 * j) = leadingDen x (offset + 1) n j := by
  have split := leadingDenSplit x offset 1 n j 0 (by decide) hj
  simpa only [Nat.one_add, pow_one, Nat.add_zero, leadingDen, pow_zero, Nat.zero_lt_one,
    if_true, one_mul] using split

theorem leadingDenOdd (x : ℕ → K) (offset n j : ℕ) (hj : j < 2 ^ n) :
    leadingDen x offset (n + 1) (2 * j + 1) =
      leadingDen x (offset + 1) n j * normalizer x offset := by
  have split := leadingDenSplit x offset 1 n j 1 (by decide) hj
  simpa [Nat.one_add, leadingDen, mul_comm] using split

/-- The increment that clears `r` trailing one bits and sets the next bit. -/
def carryIndex (r q : ℕ) : ℕ := 2 ^ r * (2 * q + 1)

private theorem carryIndexInRange (r n q : ℕ) (hq : q < 2 ^ n) :
    carryIndex r q < 2 ^ (n + 1 + r) := by
  have tail : 2 * q + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  rw [carryIndex, Nat.add_comm (n + 1) r, pow_add]
  exact (Nat.mul_lt_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) r)).mpr tail

/-- An in-range index below the final index has a first zero bit.
Its increment is a shifted odd integer. -/
theorem carryDecompose (width j : ℕ) (room : j + 1 < 2 ^ width) :
    ∃ n r q : ℕ, width = n + 1 + r ∧ q < 2 ^ n ∧ j = carryIndex r q - 1 := by
  induction width generalizing j with
  | zero => simp at room
  | succ width ih =>
    rw [pow_succ] at room
    by_cases even : j % 2 = 0
    · refine ⟨width, 0, j / 2, by omega, by omega, ?_⟩
      simp only [carryIndex, pow_zero, one_mul, Nat.add_sub_cancel]
      omega
    · have smaller : j / 2 + 1 < 2 ^ width := by omega
      obtain ⟨n, r, q, widthEq, qr, index⟩ := ih _ smaller
      have next : carryIndex (r + 1) q = 2 * carryIndex r q := by
        simp only [carryIndex, pow_succ]
        ring
      have pos : 0 < carryIndex r q := by unfold carryIndex; positivity
      refine ⟨n, r + 1, q, by omega, qr, ?_⟩
      rw [next]
      omega

/-- The lower normalizer product selects the trailing ones, and its
successor selects the first zero bit. Higher factors are common to both. -/
theorem leadingDenCarry (x : ℕ → K) (offset n r q : ℕ) (hq : q < 2 ^ n) :
    leadingDen x offset (n + 1 + r) (carryIndex r q - 1) =
      leadingDen x (offset + r + 1) n q * ∏ i ∈ range r, normalizer x (offset + i) ∧
    leadingDen x offset (n + 1 + r) (carryIndex r q) =
      leadingDen x (offset + r + 1) n q * normalizer x (offset + r) := by
  induction r generalizing offset with
  | zero =>
    have lower : carryIndex 0 q - 1 = 2 * q := by simp [carryIndex]
    refine ⟨?_, ?_⟩
    · simpa [lower] using leadingDenEven x offset n q hq
    · simpa [carryIndex] using leadingDenOdd x offset n q hq
  | succ r ih =>
    have earlier := ih (offset + 1)
    have inRange := carryIndexInRange r n q hq
    have smaller : carryIndex r q - 1 < 2 ^ (n + 1 + r) := by omega
    have positive : 0 < carryIndex r q := by unfold carryIndex; positivity
    have after : carryIndex (r + 1) q = 2 * carryIndex r q := by
      simp only [carryIndex, pow_succ]
      ring
    have before : carryIndex (r + 1) q - 1 = 2 * (carryIndex r q - 1) + 1 := by
      rw [after]
      omega
    have reindex : offset + 1 + r = offset + (r + 1) := by omega
    refine ⟨?_, ?_⟩
    · rw [Nat.add_succ, before, leadingDenOdd x offset _ _ smaller, earlier.1, reindex,
        Finset.prod_range_succ', ← mul_assoc]
      simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]
    · rw [Nat.add_succ, after, leadingDenEven x offset _ _ inRange, earlier.2, reindex]

/-- The leading coefficient of the basis entry at an interleaved index.
The lane factor and the offset high factors separate. -/
theorem interleavedLeading (x : ℕ → K) (k n j lane : ℕ)
    (inLane : lane < 2 ^ k) (inHigh : j < 2 ^ n) :
    (novel x (k + n) (2 ^ k * j + lane)).leadingCoeff =
      (leadingDen x 0 k lane * leadingDen x k n j)⁻¹ := by
  rw [novelLeading, leadingDenSplit x 0 k n j lane inLane inHigh, Nat.zero_add]

/-- The leading-coefficient multiplier for an `X` shift when the
coefficients are then read with a low-bit offset. -/
noncomputable def pairedRatio (x : ℕ → K) (k n j : ℕ) : K :=
  (leadingDen x 0 n (j + 1) * leadingDen x k n j) /
    (leadingDen x 0 n j * leadingDen x k n (j + 1))

theorem pairedRatioCarry (x : ℕ → K) (k n r q : ℕ) (hq : q < 2 ^ n)
    (nonzero : ∀ i < k + (n + 1 + r), normalizer x i ≠ 0) :
    pairedRatio x k (n + 1 + r) (carryIndex r q - 1) =
      (normalizer x r * ∏ i ∈ range r, normalizer x (k + i)) /
        ((∏ i ∈ range r, normalizer x i) * normalizer x (k + r)) := by
  have positive : 0 < carryIndex r q := by unfold carryIndex; positivity
  have after : carryIndex r q - 1 + 1 = carryIndex r q := by omega
  have low := leadingDenCarry x 0 n r q hq
  have high := leadingDenCarry x k n r q hq
  have upper₀ : leadingDen x (r + 1) n q ≠ 0 :=
    leadingDenNonzero x (r + 1) n q fun i hi => nonzero (r + 1 + i) (by omega)
  have upper₁ : leadingDen x (k + r + 1) n q ≠ 0 :=
    leadingDenNonzero x (k + r + 1) n q fun i hi => nonzero (k + r + 1 + i) (by omega)
  have earlier : (∏ i ∈ range r, normalizer x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => nonzero i (by have := Finset.mem_range.mp hi; omega)
  have pivot : normalizer x (k + r) ≠ 0 := nonzero (k + r) (by omega)
  rw [pairedRatio, after, low.1, low.2, high.1, high.2]
  simp only [Nat.zero_add]
  field_simp [upper₀, upper₁, earlier, pivot]

/-- Reading the coefficients of a single lane in the interleaved basis
inserts `k` low bits into every index. -/
noncomputable def readLane (x : ℕ → K) (k n lane : ℕ) (coeff : ℕ → K) : Polynomial K :=
  ∑ j ∈ range (2 ^ n), C (coeff j) * novel x (k + n) (2 ^ k * j + lane)

private theorem interleavedIndexLt (k n j lane : ℕ) (inLane : lane < 2 ^ k)
    (inHigh : j < 2 ^ n) : 2 ^ k * j + lane < 2 ^ (k + n) := by
  rw [pow_add]
  calc
    _ < 2 ^ k * (j + 1) := by rw [Nat.mul_add, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left (2 ^ k) inHigh

/-- Replacing the basis by an offset lane basis preserves the top
coefficient index and changes its leading coefficient by the two
normalizer products. -/
theorem readLaneLeading (x : ℕ → K) (k n lane j : ℕ) (coeff : ℕ → K)
    (inLane : lane < 2 ^ k) (inHigh : j < 2 ^ n)
    (nonzero : ∀ i < k + n, normalizer x i ≠ 0)
    (top : coeff j ≠ 0) (later : ∀ i ∈ range (2 ^ n), j < i → coeff i = 0) :
    (readLane x k n lane coeff).degree = (2 ^ k * j + lane : ℕ) ∧
    (readLane x k n lane coeff).leadingCoeff =
      coeff j * (leadingDen x 0 k lane * leadingDen x k n j)⁻¹ := by
  let term := fun i => C (coeff i) * novel x (k + n) (2 ^ k * i + lane)
  have truncate : (∑ i ∈ range (j + 1), term i) = ∑ i ∈ range (2 ^ n), term i := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt inHigh))
    intro i hi outside
    rw [show term i = C (coeff i) * novel x (k+n) (2^k*i+lane) from rfl,
      later i hi (by rw [Finset.mem_range] at outside; omega), C_0, zero_mul]
  have degree (i : ℕ) (hi : i < 2 ^ n) :
      (novel x (k + n) (2 ^ k * i + lane)).degree = (2 ^ k * i + lane : ℕ) :=
    novelDegree x (k + n) nonzero _ (interleavedIndexLt k n i lane inLane hi)
  have topDegree : (term j).degree = (2 ^ k * j + lane : ℕ) := by
    simp only [term, degree_C_mul top, degree j inHigh]
  have lower : (∑ i ∈ range j, term i).degree < (term j).degree := by
    rw [topDegree]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    intro i hi
    have index := Finset.mem_range.mp hi
    have lowerIndex : 2 ^ k * i + lane < 2 ^ k * j + lane :=
      Nat.add_lt_add_right ((Nat.mul_lt_mul_left (pow_pos (by decide) k)).mpr index) _
    by_cases h : coeff i = 0
    · rw [show term i = C (coeff i) * novel x (k + n) (2 ^ k * i + lane) from rfl,
        h, C_0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe _
    · simp only [term, degree_C_mul h, degree i (index.trans inHigh)]
      exact WithBot.coe_lt_coe.mpr lowerIndex
  change (∑ i ∈ range (2 ^ n), term i).degree = _ ∧
    (∑ i ∈ range (2 ^ n), term i).leadingCoeff = _
  rw [← truncate, Finset.sum_range_succ, degree_add_eq_right_of_degree_lt lower, topDegree,
    leadingCoeff_add_of_degree_lt lower]
  simp only [term, leadingCoeff_mul, leadingCoeff_C, interleavedLeading x k n j lane inLane inHigh,
    true_and]

/-- Multiplication by `X` raises the top outer index by one. When the
coefficient vectors are read on the same interleaved lane, the low-bit
normalizer products cancel from the ratio. -/
theorem pairedReadLeading (x : ℕ → K) (k n lane j : ℕ) (lo hi : ℕ → K)
    (inLane : lane < 2 ^ k) (next : j + 1 < 2 ^ n)
    (nonzero : ∀ i < k + n, normalizer x i ≠ 0)
    (topLo : lo j ≠ 0) (topHi : hi (j + 1) ≠ 0)
    (laterLo : ∀ i ∈ range (2 ^ n), j < i → lo i = 0)
    (laterHi : ∀ i ∈ range (2 ^ n), j + 1 < i → hi i = 0)
    (shift : lanePolynomial x n hi = X * lanePolynomial x n lo) :
    (readLane x k n lane hi).leadingCoeff =
      pairedRatio x k n j * (readLane x k n lane lo).leadingCoeff := by
  have current : j < 2 ^ n := by omega
  rw [(readLaneLeading x k n lane (j + 1) hi inLane next nonzero topHi laterHi).2,
    (readLaneLeading x k n lane j lo inLane current nonzero topLo laterLo).2]
  have ordinary (p : ℕ → K) : readLane x 0 n 0 p = lanePolynomial x n p := by
    simp [readLane, lanePolynomial]
  have lowNorm (i : ℕ) (hi : i < 0 + n) := nonzero i (by omega)
  have same := congrArg leadingCoeff shift
  rw [leadingCoeff_mul, leadingCoeff_X, one_mul, ← ordinary hi, ← ordinary lo,
    (readLaneLeading x 0 n 0 (j+1) hi (by decide) next lowNorm topHi laterHi).2,
    (readLaneLeading x 0 n 0 j lo (by decide) current lowNorm topLo laterLo).2] at same
  simp only [leadingDen, one_mul] at same
  have low₀ := leadingDenNonzero x 0 n j (fun i h => nonzero _ (by omega))
  have high₀ := leadingDenNonzero x 0 n (j + 1) (fun i h => nonzero _ (by omega))
  have loShift := leadingDenNonzero x k n j (fun i h => nonzero _ (by omega))
  have hiShift := leadingDenNonzero x k n (j + 1) (fun i h => nonzero _ (by omega))
  have laneNorm := leadingDenNonzero x 0 k lane (fun i h => nonzero _ (by omega))
  have hiCoefficient :
      hi (j + 1) = lo j * (leadingDen x 0 n j)⁻¹ * leadingDen x 0 n (j + 1) := by
    rw [← same, mul_assoc, inv_mul_cancel₀ high₀, mul_one]
  rw [hiCoefficient, pairedRatio]
  field_simp [low₀, high₀, loShift, hiShift, laneNorm]

/-- The degree bound for one local lane once the coefficients above the
fixed pad prefix vanish. At most four low bits are inserted. -/
theorem readLanePrefixDegree (x : ℕ → K) (k lane : ℕ) (coeff : ℕ → K)
    (width : k ≤ 4) (inLane : lane < 2 ^ k)
    (nonzero : ∀ i < k + 7, normalizer x i ≠ 0)
    (tail : ∀ i ≥ 88, coeff i = 0) : (readLane x k 7 lane coeff).natDegree ≤ 1407 := by
  let term := fun i => C (coeff i) * novel x (k + 7) (2 ^ k * i + lane)
  have shrink : (∑ i ∈ range 88, term i) = ∑ i ∈ range (2 ^ (7 : ℕ)), term i := by
    apply Finset.sum_subset (Finset.range_mono (by decide))
    intro i _ outside
    have late : 88 ≤ i := le_of_not_gt (fun hi => outside (Finset.mem_range.mpr hi))
    simp only [term, tail i late, C_0, zero_mul]
  rw [natDegree_le_iff_degree_le]
  change (∑ i ∈ range (2 ^ (7 : ℕ)), term i).degree ≤ _
  rw [← shrink]
  apply (degree_sum_le _ _).trans (Finset.sup_le ?_)
  intro i hi
  have bound : i ≤ 87 := by have := Finset.mem_range.mp hi; omega
  have power : (2 : ℕ) ^ k ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) width
  have index : 2 ^ k * i + lane ≤ 1407 := by
    have product := Nat.mul_le_mul power bound
    omega
  by_cases zero : coeff i = 0
  · simp [term, zero]
  · simp only [term, degree_C_mul zero,
      novelDegree x (k + 7) nonzero _ (interleavedIndexLt k 7 i lane inLane (by omega))]
    exact WithBot.coe_le_coe.mpr index

private theorem weightedLeading {ι : Type*} [Fintype ι]
    (p : ι → Polynomial K) (coeff : ι → K) (j : ι)
    (nonzero : p j ≠ 0) (top : coeff j ≠ 0)
    (earlier : ∀ i, coeff i ≠ 0 → i ≠ j → (p i).degree < (p j).degree) :
    (∑ i, C (coeff i) * p i).leadingCoeff = coeff j * (p j).leadingCoeff := by
  classical
  let term := fun i => C (coeff i) * p i
  have before :
      (∑ i ∈ Finset.univ.erase j, term i).degree < (term j).degree := by
    have topDegree : (term j).degree = (p j).degree := degree_C_mul top
    have aboveBot : ⊥ < (p j).degree := by
      rw [degree_eq_natDegree nonzero]
      exact WithBot.bot_lt_coe _
    rw [topDegree]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff aboveBot).mpr ?_)
    intro i hi
    by_cases zero : coeff i = 0
    · simp only [term, zero, C_0, zero_mul, degree_zero]
      exact aboveBot
    · rw [show (term i).degree = (p i).degree from degree_C_mul zero]
      exact earlier i zero (Finset.ne_of_mem_erase hi)
  change (∑ i, term i).leadingCoeff = _
  rw [← Finset.sum_erase_add Finset.univ term (Finset.mem_univ j),
    leadingCoeff_add_of_degree_lt before]
  simp only [term, leadingCoeff_mul, leadingCoeff_C]

/-- A combination with a unique top column inherits that column's
leading ratio. The ratios of the other columns may vary. -/
theorem pairedSumLeading {ι : Type*} [Fintype ι]
    (p q : ι → Polynomial K) (coeff scale : ι → K)
    (degree : ι → ℕ) (step : ℕ) (j : ι) (top : coeff j ≠ 0)
    (degreeLo : ∀ i, (p i).degree = (degree i : WithBot ℕ))
    (degreeHi : ∀ i, (q i).degree = (degree i + step : ℕ))
    (ratio : ∀ i, (q i).leadingCoeff = scale i * (p i).leadingCoeff)
    (earlier : ∀ i, coeff i ≠ 0 → i ≠ j → degree i < degree j) :
    (∑ i, C (coeff i) * p i) ≠ 0 ∧
      (∑ i, C (coeff i) * q i).leadingCoeff =
        scale j * (∑ i, C (coeff i) * p i).leadingCoeff := by
  have loNZ : p j ≠ 0 := by
    intro zero
    simpa [zero, degree_zero] using degreeLo j
  have hiNZ : q j ≠ 0 := by
    intro zero
    have eq := degreeHi j
    rw [zero, degree_zero] at eq
    exact WithBot.bot_ne_coe eq
  have loTop := weightedLeading p coeff j loNZ top (by
    intro i hi different
    rw [degreeLo i, degreeLo j]
    exact WithBot.coe_lt_coe.mpr (earlier i hi different))
  have hiTop := weightedLeading q coeff j hiNZ top (by
    intro i hi different
    rw [degreeHi i, degreeHi j]
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right (earlier i hi different) _))
  refine ⟨leadingCoeff_ne_zero.mp (loTop ▸ ?_), ?_⟩
  · exact mul_ne_zero top (leadingCoeff_ne_zero.mpr loNZ)
  · rw [hiTop, loTop, ratio]
    ring

/-- The 59 paired columns used by the fixed-tape certificate leave at
least 29 leading indices in each parity class, including when fewer than
28 rows are opened. -/
theorem parityColumnRoom (queries parity : ℕ) (q : queries ≤ 28) (bit : parity < 2) :
    29 ≤ ((Ico queries (queries + 59)).filter fun j => j % 2 = parity).card := by
  have counts : ∀ queries : Fin 29, ∀ parity : Fin 2,
      29 ≤ ((Ico queries.val (queries.val + 59)).filter fun j => j % 2 = parity.val).card := by
    decide +kernel
  exact counts ⟨queries, by omega⟩ ⟨parity, bit⟩

section FieldSampling

variable {P V : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
variable [AddCommGroup V] [Module K V]

/-- If a class of directions has more dimensions than the current rank,
it contains a nonzero direction fixing the earlier observations. -/
theorem classDirection (old : P →ₗ[K] V) (part : Submodule K P)
    (room : finrank K (range old) < finrank K part) :
    ∃ v ∈ part, old v = 0 ∧ v ≠ 0 := by
  let restricted := old.domRestrict part
  have sub : range restricted ≤ range old := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v.val, rfl⟩
  have bound := Submodule.finrank_mono sub
  have dim := finrank_range_add_finrank_ker restricted
  have pos : 0 < finrank K (ker restricted) := by omega
  haveI := finrank_pos_iff.mp pos
  obtain ⟨v, nonzero⟩ := exists_ne (0 : ker restricted)
  refine ⟨v.val.val, v.val.property, mem_ker.mp v.property, ?_⟩
  intro zero
  exact nonzero (Subtype.ext (Subtype.ext zero))

/-- Evaluating the lower and shifted columns at one newly sampled point
provides two field observations. -/
noncomputable def evalPair (lo hi : P →ₗ[K] Polynomial K) (z : K) : P →ₗ[K] (K × K) :=
  ((leval z).comp lo).prod ((leval z).comp hi)

private theorem leadingMinor (p q r s : Polynomial K) (a b : K)
    (hp : p ≠ 0) (hr : r ≠ 0) (hq : q.leadingCoeff = a * p.leadingCoeff)
    (hs : s.leadingCoeff = b * r.leadingCoeff) (different : a ≠ b) :
    p * s - r * q ≠ 0 := by
  intro zero
  have equality := congrArg leadingCoeff (sub_eq_zero.mp zero)
  rw [leadingCoeff_mul, leadingCoeff_mul, hq, hs] at equality
  have product : (b - a) * p.leadingCoeff * r.leadingCoeff = 0 := by
    calc
      _ = p.leadingCoeff * (b * r.leadingCoeff) - r.leadingCoeff * (a * p.leadingCoeff) := by ring
      _ = 0 := sub_eq_zero.mpr equality
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr different.symm)
    (leadingCoeff_ne_zero.mpr hp)) (leadingCoeff_ne_zero.mpr hr)) product

omit [FiniteDimensional K P] in
private theorem pairSurj (old : P →ₗ[K] V) (lo hi : P →ₗ[K] Polynomial K)
    (z : K) (a b : ker old)
    (determinant : (lo a.val).eval z * (hi b.val).eval z -
      (lo b.val).eval z * (hi a.val).eval z ≠ 0) :
    Function.Surjective ((evalPair lo hi z).domRestrict (ker old)) := by
  let p := (lo a.val).eval z
  let q := (hi a.val).eval z
  let r := (lo b.val).eval z
  let s := (hi b.val).eval z
  let f := (evalPair lo hi z).domRestrict (ker old)
  have hd : p * s - r * q ≠ 0 := determinant
  have hd' : s * p - r * q ≠ 0 := by rwa [mul_comm s p]
  have fa : f a = (p, q) := rfl
  have fb : f b = (r, s) := rfl
  rintro ⟨u, v⟩
  refine ⟨((u * s - r * v) / (p * s - r * q)) • a +
    ((p * v - u * q) / (p * s - r * q)) • b, ?_⟩
  change f _ = (u, v)
  rw [map_add, map_smul, map_smul, fa, fb]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hd, hd'] <;> ring

/-- Two classes with different leading-coefficient ratios add exactly
two ranks to the old observations. For fixed earlier observations, at
most twice the degree bound many field points lack this guarantee. -/
theorem pairedFieldRankGrowth (old : P →ₗ[K] V) (lo hi : P →ₗ[K] Polynomial K)
    (left right : Submodule K P) (a : K) (D : ℕ)
    (leftRoom : finrank K (range old) < finrank K left)
    (rightRoom : finrank K (range old) < finrank K right)
    (leftLead : ∀ v ∈ left, v ≠ 0 →
      lo v ≠ 0 ∧ (hi v).leadingCoeff = a * (lo v).leadingCoeff)
    (rightLead : ∀ v ∈ right, v ≠ 0 → lo v ≠ 0 ∧
      ∃ b ≠ a, (hi v).leadingCoeff = b * (lo v).leadingCoeff)
    (degreeBound : ∀ v, (lo v).natDegree ≤ D ∧ (hi v).natDegree ≤ D) :
    ∃ bad : Finset K, bad.card ≤ 2 * D ∧
      ∀ z ∉ bad,
        finrank K (range (old.prod (evalPair lo hi z))) = finrank K (range old) + 2 := by
  classical
  obtain ⟨u, hu, fixedU, nonzeroU⟩ := classDirection old left leftRoom
  obtain ⟨v, hv, fixedV, nonzeroV⟩ := classDirection old right rightRoom
  obtain ⟨loU, hiU⟩ := leftLead u hu nonzeroU
  obtain ⟨loV, b, different, hiV⟩ := rightLead v hv nonzeroV
  let minor := lo u * hi v - lo v * hi u
  have nonzero := leadingMinor (lo u) (hi u) (lo v) (hi v) a b loU loV hiU hiV different.symm
  have capped : minor.natDegree ≤ 2 * D := by
    have leftDegree := (natDegree_mul_le (p := lo u) (q := hi v)).trans
      (Nat.add_le_add (degreeBound u).1 (degreeBound v).2)
    have rightDegree := (natDegree_mul_le (p := lo v) (q := hi u)).trans
      (Nat.add_le_add (degreeBound v).1 (degreeBound u).2)
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  refine ⟨minor.roots.toFinset, ?_, ?_⟩
  · exact minor.roots.toFinset_card_le.trans ((card_roots' _).trans capped)
  · intro z good
    have det : minor.eval z ≠ 0 := fun zero =>
      good (Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr zero))
    have onto := pairSurj old lo hi z ⟨u, mem_ker.mpr fixedU⟩ ⟨v, mem_ker.mpr fixedV⟩
      (by simpa only [minor, eval_sub, eval_mul] using det)
    rw [rankIncrement, residual, range_eq_top.mpr onto, finrank_top, finrank_prod]
    simp

end FieldSampling

/-- A conditional exceptional-set bound stays valid when the set is
selected by an earlier history. Each history is paired with a fresh
uniform field draw. -/
theorem conditionalFieldCount {H A : Type*} [Fintype H] [Fintype A]
    (bad : H → Finset A) (bound : ℕ) (bounded : ∀ h, (bad h).card ≤ bound) :
    Nat.card {p : H × A // p.2 ∈ bad p.1} ≤ Fintype.card H * bound := by
  classical
  let split : {p : H × A // p.2 ∈ bad p.1} ≃ Σ h : H, ↥(bad h) :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      invFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr split, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : H, bound := Finset.sum_le_sum fun h _ =>
      (Fintype.card_coe (bad h)).le.trans (bounded h)
    _ = _ := by simp

section IdealTape

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Ideal tapes that hit an exceptional set at some step. Each set may be
chosen using the complete prefix before that step. -/
def idealBadTapes (exception : (n : ℕ) → (Fin n → A) → Finset A) :
    (n : ℕ) → Finset (Fin n → A)
  | 0 => ∅
  | n + 1 =>
    ((Finset.univ ×ˢ idealBadTapes exception n) ∪
      univ.biUnion (fun h : Fin n → A => exception n h ×ˢ {h})).map
      (Fin.snocEquiv (fun _ : Fin (n + 1) => A)).toEmbedding

theorem idealBadTapesSnoc (exception : (n : ℕ) → (Fin n → A) → Finset A)
    (n : ℕ) (history : Fin n → A) (point : A) :
    Fin.snoc history point ∈ idealBadTapes exception (n + 1) ↔
      history ∈ idealBadTapes exception n ∨ point ∈ exception n history := by
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => A)
  change e (point, history) ∈
    ((Finset.univ ×ˢ idealBadTapes exception n) ∪
      univ.biUnion (fun h : Fin n → A => exception n h ×ˢ {h})).map e.toEmbedding ↔ _
  simp [Finset.mem_map]

/-- A uniform ideal tape has at most the sum of the conditional exceptional
probabilities. The factor of the alphabet size on the left expresses the
bound using integer counts. -/
theorem idealBadTapesCard (exception : (n : ℕ) → (Fin n → A) → Finset A)
    (bound : ℕ) (bounded : ∀ n h, (exception n h).card ≤ bound) (steps : ℕ) :
    (idealBadTapes exception steps).card * Fintype.card A ≤
      steps * bound * (Fintype.card A) ^ steps := by
  let size := Fintype.card A
  induction steps with
  | zero => simp [idealBadTapes]
  | succ n ih =>
    have fresh :
        (univ.biUnion (fun h : Fin n → A => exception n h ×ˢ {h})).card ≤
          size ^ n * bound := calc
      _ ≤ ∑ h : Fin n → A, (exception n h ×ˢ {h}).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n → A, bound := by
        apply Finset.sum_le_sum
        intro h _
        simpa using bounded n h
      _ = _ := by simp [size, Fintype.card_fin]
    have stepBound : (idealBadTapes exception (n + 1)).card ≤
        size * (idealBadTapes exception n).card + size ^ n * bound := by
      change (((Finset.univ ×ˢ idealBadTapes exception n) ∪
        univ.biUnion (fun h : Fin n → A => exception n h ×ˢ {h})).map
        (Fin.snocEquiv (fun _ : Fin (n + 1) => A)).toEmbedding).card ≤ _
      rw [Finset.card_map]
      apply (Finset.card_union_le _ _).trans
      rw [Finset.card_product, Finset.card_univ]
      exact Nat.add_le_add_left fresh _
    calc
      (idealBadTapes exception (n + 1)).card * size ≤
          (size * (idealBadTapes exception n).card + size ^ n * bound) * size :=
        Nat.mul_le_mul_right _ stepBound
      _ = size * ((idealBadTapes exception n).card * size) + bound * size ^ (n + 1) := by
        rw [pow_succ]
        ring
      _ ≤ size * (n * bound * size ^ n) + bound * size ^ (n + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left size ih) _
      _ = (n + 1) * bound * size ^ (n + 1) := by
        rw [pow_succ]
        ring

end IdealTape

#print axioms subspaceMonic
#print axioms novelLeading
#print axioms interleavedLeading
#print axioms leadingDenCarry
#print axioms carryDecompose
#print axioms pairedRatioCarry
#print axioms readLaneLeading
#print axioms pairedReadLeading
#print axioms readLanePrefixDegree
#print axioms pairedSumLeading
#print axioms parityColumnRoom
#print axioms pairedFieldRankGrowth
#print axioms conditionalFieldCount
#print axioms idealBadTapesSnoc
#print axioms idealBadTapesCard

end Hinoki.SecondTreeHiding
