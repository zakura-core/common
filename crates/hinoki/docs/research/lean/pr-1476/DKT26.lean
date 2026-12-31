import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import Mathlib.FieldTheory.Finite.Extension

/-!
Turn the policy's two integer inequalities into the analytic hypotheses
of the formal scalar DKT theorem. The same inequalities hold after
puncturing to sufficiently many defined rows by `restrictDktGeometry`.
-/

namespace HinokiDKT26

open ReedSolomon ReedSolomon.HiddenDerivative Polynomial

noncomputable section

theorem slack (n d a m : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hm : 3 ≤ m)
    (gap : (2 * m + 1)^2 * d * n ≤ (2 * m * a)^2) :
    ∃ η : ℝ, 0 < η ∧ johnsonM n d η = m ∧ johnsonAgreement n d η * n ≤ a := by
  have dn : d < n := by omega
  have nPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have mPos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let x := √(johnsonRhoMinus n d)
  have xPos : 0 < x := Real.sqrt_pos.2 (johnsonRhoMinus_pos hd dn)
  let η := x / (2 * m)
  have scale : (0 : ℝ) < 2 * m := by positivity
  have ηPos : 0 < η := div_pos xPos scale
  have xSquare : x ^ 2 = (d : ℝ) / n :=
    Real.sq_sqrt (johnsonRhoMinus_pos hd dn).le
  have xTimes : (x * n) ^ 2 = (d : ℝ) * n := by
    rw [mul_pow, xSquare]
    field_simp
  have mulBound : (2 * (m : ℝ) + 1) * (x * n) ≤ 2 * m * a := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, xTimes, ← mul_assoc]
    exact_mod_cast gap
  refine ⟨η, ηPos, ?_, ?_⟩
  · have ηEq : x / (2 * η) = (m : ℝ) := by
      dsimp [η]
      field_simp [xPos.ne']
    change max ⌈x / (2 * η)⌉₊ 3 = m
    rw [ηEq, Nat.ceil_natCast, max_eq_left hm]
  · change (x + η) * n ≤ (a : ℝ)
    have eq : (x + η) * n = ((2 * (m : ℝ) + 1) * (x * n)) / (2 * m) := by
      dsimp [η]
      field_simp
    rw [eq, div_le_iff₀ scale, mul_comm (a : ℝ)]
    exact mulBound

open Classical in
/-- A set of exceptional challenges is fixed before each candidate
    polynomial and applies to its entire agreement set. -/
theorem exactScalar {F : Type*} [Field F] {n d a m count : ℕ}
    (x : Fin n ↪ F) (u v : Fin n → F)
    (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hm : 3 ≤ m)
    (gap : (2 * m + 1)^2 * d * n ≤ (2 * m * a)^2)
    (budget : n^2 * (2 * m + 1)^3 ≤ 3 * d * (count - 1)) :
    ∃ except : Finset F, except.card < count ∧
      ∀ z ∉ except, ∀ P : F[X], P.degree < d + 1 →
        a ≤ (polynomialAgreementSet x (fun i => u i + z * v i) P).card →
        HasExactCorrelatedPair x u v (RingHom.id F) (d + 1) z P := by
  classical
  obtain ⟨η, ηPos, multiplicity, threshold⟩ := slack n d a m hd hdn hm gap
  obtain ⟨except, hcard, correlated⟩ :=
    exists_johnson_line_exactCorrelatedPair x u v hd hdn ηPos threshold
  have closed := johnsonExceptionCount_lt_closed hd hdn ηPos threshold
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have eq : (8 / 3 : ℝ) * n * johnsonT n d η ^ 3 / johnsonRhoMinus n d =
      (n : ℝ)^2 * (2 * m + 1)^3 / (3 * d) := by
    unfold johnsonT johnsonRhoMinus
    rw [multiplicity]
    field_simp
    ring
  rw [eq] at closed
  have estimate : (n : ℝ)^2 * (2 * m + 1)^3 / (3 * d) ≤ ((count - 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm _ (3 * (d : ℝ))]
    exact_mod_cast budget
  have c : (except.card : ℝ) < ((count - 1 : ℕ) : ℝ) := (hcard.trans_lt closed).trans_le estimate
  exact ⟨except, Nat.lt_of_lt_of_le (Nat.cast_lt.mp c) (Nat.sub_le _ _), correlated⟩

#print axioms exactScalar

section Lanes

open Finset
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def evalVec {V : Type*} [AddCommGroup V] [Module F V] {k : ℕ}
    (p : Fin k → V) (x : F) : V := ∑ j, x ^ j.val • p j

private def poly {k : ℕ} (p : Fin k → E) : E[X] := ∑ j, monomial j.val (p j)

private theorem polyEval {k : ℕ} (p : Fin k → E) (x : E) :
    (poly p).eval x = evalVec p x := by
  simp [poly, evalVec, eval_finsetSum, smul_eq_mul, mul_comm]

private theorem polyDegree {k : ℕ} (p : Fin k → E) : (poly p).degree < k := by
  classical
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp only [poly, finsetSum_coeff]
  exact sum_eq_zero fun i _ => coeff_monomial_of_ne _ (by have := i.isLt; omega)

private theorem coeffEval {k : ℕ} (P : E[X]) (h : P.degree < k) (x : E) :
    evalVec (fun i : Fin k => P.coeff i.val) x = P.eval x := by
  rw [← polyEval]
  congr 1
  ext j
  classical
  by_cases hj : j < k
  · rw [poly, finsetSum_coeff, sum_eq_single (⟨j, hj⟩ : Fin k)]
    · simp [coeff_monomial]
    · intro i _ ne
      exact coeff_monomial_of_ne _ (fun he => ne (Fin.ext he.symm))
    · simp
  · rw [(degree_lt_iff_coeff_zero _ _).mp h _ (Nat.le_of_not_gt hj), poly, finsetSum_coeff]
    exact sum_eq_zero fun i _ => coeff_monomial_of_ne _ (by have := i.isLt; omega)

private theorem polyCoeff {k : ℕ} (p : Fin k → E) (i : Fin k) :
    (poly p).coeff i.val = p i := by
  classical
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ ne
    exact coeff_monomial_of_ne _ (fun h => ne (Fin.ext h.symm))
  · simp

theorem interleavedOverlap {n d w : ℕ} (x : Fin n ↪ F)
    (p q : Fin (d + 1) → Fin w → F) (ne : p ≠ q) (S : Finset (Fin n))
    (same : ∀ i ∈ S, evalVec p (x i) = evalVec q (x i)) : S.card ≤ d := by
  classical
  by_contra! many
  apply ne
  funext j lane
  let l := poly fun k => p k lane
  let r := poly fun k => q k lane
  have ltL : l.natDegree ≤ d := by
    apply (natDegree_le_iff_coeff_eq_zero).mpr
    intro k hk
    exact (degree_lt_iff_coeff_zero _ _).mp (polyDegree _) _ (by omega)
  have ltR : r.natDegree ≤ d := by
    apply (natDegree_le_iff_coeff_eq_zero).mpr
    intro k hk
    exact (degree_lt_iff_coeff_zero _ _).mp (polyDegree _) _ (by omega)
  have eq : l = r := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : S => x i.val) (x.injective.comp Subtype.val_injective)
    · intro i
      dsimp [l, r]
      rw [polyEval, polyEval]
      have h := congrArg (Pi.evalAddMonoidHom (fun _ : Fin w => F) lane) (same i.val i.property)
      simpa [evalVec, map_sum, Pi.smul_apply, smul_eq_mul] using h
    · simpa using lt_of_le_of_lt (max_le ltL ltR) many
  exact (polyCoeff (fun k => p k lane) j).symm.trans
    ((congrArg (fun P : F[X] => P.coeff j.val) eq).trans (polyCoeff (fun k => q k lane) j))

private theorem projectEval {V : Type*} [AddCommGroup V] [Module F V] {k : ℕ}
    (e : E ≃ₗ[F] V) (p : Fin k → E) (x : F) :
    e (evalVec p (algebraMap F E x)) = evalVec (fun i => e (p i)) x := by
  unfold evalVec
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← map_pow, smul_eq_mul, ← Algebra.smul_def, e.map_smul]

/-- Packing row lanes into a field extension preserves the exceptional
    set bound. All lanes share the exact same matching positions. -/
theorem exactPacked [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    {n d a m count : ℕ} (e : E ≃ₗ[F] V) (x : Fin n ↪ F) (u v : Fin n → V)
    (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hm : 3 ≤ m)
    (gap : (2 * m + 1)^2 * d * n ≤ (2 * m * a)^2)
    (budget : n^2 * (2 * m + 1)^3 ≤ 3 * d * (count - 1)) :
    ∃ except : Finset F, except.card < count ∧
      ∀ z ∉ except, ∀ p : Fin (d + 1) → V, ∀ S : Finset (Fin n), a ≤ S.card →
        (∀ i ∈ S, evalVec p (x i) = (1 - z) • u i + z • v i) →
        ∃ lo hi : Fin (d + 1) → V,
          ∀ i ∈ S, evalVec lo (x i) = u i ∧ evalVec hi (x i) = v i := by
  classical
  let xf : Fin n ↪ E := x.trans ⟨algebraMap F E, (algebraMap F E).injective⟩
  let f := fun i => e.symm (u i)
  let g := fun i => e.symm (v i - u i)
  obtain ⟨bad, cap, good⟩ := exactScalar xf f g hd hdn hm gap budget
  let except := univ.filter fun z : F => algebraMap F E z ∈ bad
  have size : except.card ≤ bad.card :=
    card_le_card_of_injOn (algebraMap F E) (fun _ hz => (mem_filter.mp hz).2)
      (algebraMap F E).injective.injOn
  refine ⟨except, size.trans_lt cap, ?_⟩
  intro z hz p S enough agrees
  have outside : algebraMap F E z ∉ bad := fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩)
  let P := poly fun j => e.symm (p j)
  have subset : S ⊆ polynomialAgreementSet xf (fun i => f i + algebraMap F E z * g i) P := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change P.eval (algebraMap F E (x i)) = f i + algebraMap F E z * g i
    apply e.injective
    rw [polyEval, projectEval, map_add, ← Algebra.smul_def, e.map_smul]
    simp only [f, g, LinearEquiv.apply_symm_apply, agrees i hi]
    rw [sub_smul, one_smul, smul_sub]
    abel
  obtain ⟨pair, dlo, dhi, _, same⟩ := good _ outside P (polyDegree _) (enough.trans (card_le_card subset))
  let lo := fun j : Fin (d + 1) => e (pair.1.coeff j.val)
  let diff := fun j : Fin (d + 1) => e (pair.2.coeff j.val)
  refine ⟨lo, lo + diff, ?_⟩
  intro i hi
  have membership := subset hi
  have inSet : i ∈ commonPolynomialAgreementSet xf f g pair.1 pair.2 := by
    rw [← same]
    simpa using membership
  obtain ⟨l, r⟩ := (mem_filter.mp inSet).2
  have hl : evalVec lo (x i) = u i := by
    rw [← projectEval, coeffEval _ dlo]
    change pair.1.eval (algebraMap F E (x i)) = f i at l
    simpa [f] using congrArg e l
  have hr : evalVec diff (x i) = v i - u i := by
    rw [← projectEval, coeffEval _ dhi]
    change pair.2.eval (algebraMap F E (x i)) = g i at r
    simpa [g] using congrArg e r
  refine ⟨hl, ?_⟩
  have add : evalVec (lo + diff) (x i) = evalVec lo (x i) + evalVec diff (x i) := by
    simp [evalVec, Pi.add_apply, smul_add, sum_add_distrib]
  rw [add, hl, hr]
  abel

/-- A degree-width extension suffices for the vector alphabet of an
    interleaved commitment, regardless of how many rows are defined. -/
theorem exactInterleaved [Fintype F] [CharP F 2] {w n d a m count : ℕ} [NeZero w]
    (x : Fin n ↪ F) (u v : Fin n → Fin w → F)
    (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hm : 3 ≤ m)
    (gap : (2 * m + 1)^2 * d * n ≤ (2 * m * a)^2)
    (budget : n^2 * (2 * m + 1)^3 ≤ 3 * d * (count - 1)) :
    ∃ except : Finset F, except.card < count ∧
      ∀ z ∉ except, ∀ p : Fin (d + 1) → Fin w → F, ∀ S : Finset (Fin n), a ≤ S.card →
        (∀ i ∈ S, evalVec p (x i) = (1 - z) • u i + z • v i) →
        ∃ lo hi : Fin (d + 1) → Fin w → F,
          ∀ i ∈ S, evalVec lo (x i) = u i ∧ evalVec hi (x i) = v i :=
  exactPacked (Module.finBasisOfFinrankEq F (FiniteField.Extension F 2 w)
    (FiniteField.finrank_extension F 2 w)).equivFun x u v hd hdn hm gap budget

#print axioms exactInterleaved

end Lanes

end

end HinokiDKT26
