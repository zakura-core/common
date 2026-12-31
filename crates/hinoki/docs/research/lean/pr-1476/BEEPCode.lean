import BEEP34
import DKT26
import ArkLib.Data.CodingTheory.JohnsonBound.Pairwise

namespace HinokiBEEPCode

open BEEP.Scalar Finset HinokiBEEP34 HinokiDKT26 Polynomial

noncomputable section

variable {F κ : Type*} [Field F] [Fintype F] [Fintype κ]

private def agreeRows {α : Type*} {n : ℕ} (u v : Fin n → α) : Finset (Fin n) :=
  @Finset.filter _ (fun i => u i = v i) (fun _ => Classical.propDecidable _) univ

private def diffRows {α : Type*} {n : ℕ} (u v : Fin n → α) : Finset (Fin n) :=
  @Finset.filter _ (fun i => u i ≠ v i) (fun _ => Classical.propDecidable _) univ

@[simp] private theorem memAgree {u v : Fin n → α} {i : Fin n} :
    i ∈ agreeRows u v ↔ u i = v i := by
  classical
  simp [agreeRows]

@[simp] private theorem memDiff {u v : Fin n → α} {i : Fin n} :
    i ∈ diffRows u v ↔ u i ≠ v i := by
  classical
  simp [diffRows]

private theorem distanceCount {α : Type*} {n : ℕ} (u v : Fin n → α) :
    (diffRows u v).card + (agreeRows u v).card = n := by
  classical
  have disjoint : Disjoint (diffRows u v) (agreeRows u v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (memDiff.mp hi) (memAgree.mp hj)
  have merged : diffRows u v ∪ agreeRows u v = univ := by
    ext i
    simp only [mem_union, memDiff, memAgree, mem_univ, iff_true]
    exact (Classical.em (u i = v i)).symm
  rw [← card_union_of_disjoint disjoint, merged, card_univ, Fintype.card_fin]

private theorem relDistRows {α : Type*} {n : ℕ} (u v : Fin n → α) :
    relDist u v = ((diffRows u v).card : ℝ) / ↑n := by
  simp only [relDist, diffRows, Fintype.card_fin]
  congr 3
  ext i
  simp

/-- A Johnson list bound at `first` on the full domain stays valid on
    any puncturing and at higher agreement thresholds. -/
private theorem listCount {α C : Type*} [Fintype C] {n rows d first a cap : ℕ}
    (hn : 0 < n) (hfull : n ≤ rows) (hi : first ≤ a) (ha : a ≤ n)
    (pos : rows * d < first * first)
    (bound : rows * (first - d) / (first * first - rows * d) ≤ cap)
    (enc : C → Fin n → α) (word : Fin n → α)
    (overlap : ∀ c q, c ≠ q → (agreeRows (enc c) (enc q)).card ≤ d) :
    ((univ.filter fun c => relDist (enc c) word ≤ radius n a).card) ≤ cap := by
  classical
  let list := univ.filter fun c => relDist (enc c) word ≤ radius n a
  let S := fun c => agreeRows (enc c) word
  have realN : (0 : ℝ) < n := by positivity
  have close : ∀ c ∈ list, first ≤ (S c).card := by
    intro c hc
    have h := (mem_filter.mp hc).2
    have less : (diffRows (enc c) word).card ≤ n - a := by
      rw [relDistRows, radius] at h
      exact_mod_cast (div_le_div_iff_of_pos_right realN).mp h
    have count := distanceCount (enc c) word
    change first ≤ (agreeRows (enc c) word).card
    omega
  have joint : ∀ c ∈ list, ∀ q ∈ list, c ≠ q → ((S c) ∩ (S q)).card ≤ d := by
    intro c _ q _ ne
    apply (card_le_card ?_).trans (overlap c q ne)
    intro i mem
    simp only [S, mem_inter, memAgree] at mem ⊢
    exact mem.1.trans mem.2.symm
  have mass := card_mul_sq_sub_card_mul_le_of_inter_card_le list S first d close joint
  rw [Fintype.card_fin] at mass
  have nd : n * d ≤ rows * d := Nat.mul_le_mul_right d hfull
  have den : 0 < first * first - rows * d := by omega
  refine ((Nat.le_div_iff_mul_le den).mpr ?_).trans bound
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left nd _)).trans
    (mass.trans (Nat.mul_le_mul_right _ hfull))

omit [Fintype κ] in
/-- A product of independent probes has at most `degree ^ m` zero
    seeds when each nonzero message evaluates to a nonzero polynomial. -/
theorem zeroEvader {n w m degree : ℕ}
    (R : Setup F (Fin w → F) κ (Fin n) (Fin m → F)) (p : (κ → F) → F[X])
    (nonzero : ∀ c, c ≠ 0 → p c ≠ 0 ∧ (p c).natDegree ≤ degree)
    (eval : ∀ z c, R.φ z c = 0 ↔ ∀ i, (p c).eval (z i) = 0) :
    R.IsErrorBound ((degree ^ m : ℕ) / Fintype.card (Fin m → F)) := by
  classical
  refine ⟨by positivity, ?_⟩
  intro c hc
  obtain ⟨hp, hd⟩ := nonzero c hc
  let roots := (p c).roots.toFinset
  let good := univ.filter fun z => R.φ z c = 0
  let pack : ↥good → Fin m → ↥roots := fun z i =>
    ⟨z.val i, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
      ((eval z.val c).mp (mem_filter.mp z.property).2 i))⟩
  have inj : Function.Injective pack := by
    intro z t eq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun eq i)
  have count := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at count
  have size := count.trans (Nat.pow_le_pow_left
    ((p c).roots.toFinset_card_le.trans ((card_roots' (p c)).trans hd)) _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

variable [CharP F 2] {Z : Type*} [Fintype Z] [Nonempty Z]

/-- Instantiate the all-replies BEEP count on a punctured interleaved
    Reed–Solomon code. `coeffs` identifies the message basis with the
    monomial basis on the same defined rows. -/
theorem deepForCode {n rows d w a first loss mult bound cap cutoff zeroCount : ℕ} [NeZero w]
    (R : Setup F (Fin w → F) κ (Fin n) Z) (points : Fin n ↪ F)
    (coeffs : (κ → F) ≃ (Fin (d + 1) → Fin w → F))
    (encoded : ∀ c i, R.enc c i = evalVec (coeffs c) (points i))
    (fold : ∀ u v : Fin n → Fin w → F, ∀ z i,
      R.fold u v z i = (1 - z) • u i + z • v i)
    (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hm : 3 ≤ mult)
    (ha : a ≤ n) (hrows : n ≤ rows) (hfirst : first ≤ a - loss) (hdFirst : d < first)
    (gap : (2 * mult + 1)^2 * d * n ≤ (2 * mult * a)^2)
    (mcaBudget : n^2 * (2 * mult + 1)^3 ≤ 3 * d * (bound - 1))
    (listPos : rows * d < first * first)
    (listBudget : rows * (first - d) / (first * first - rows * d) ≤ cap)
    (cut : max 2 (1 + (rows - first + loss) / (loss + 1)) < cutoff)
    (zero : R.IsErrorBound (zeroCount / Fintype.card Z))
    (u v : Fin n → Fin w → F) (bad : Finset Z) (inside : ∀ z ∈ bad,
      cutoff + 2 * cap ≤ R.maxDeepBad u v (radius n a) loss z) :
    (cutoff * (cutoff - 1) * (cutoff - max 2 (1 + (rows - first + loss) / (loss + 1))) *
      Fintype.card Z) * bad.card ≤ ((bound * cap) ^ 3 * zeroCount) * Fintype.card Z := by
  classical
  let line := max 2 (1 + (rows - first + loss) / (loss + 1))
  have hn : 0 < n := by omega
  have short : ∀ c q, c ≠ q → (agreeRows (R.enc c) (R.enc q)).card ≤ d := by
    intro c q ne
    exact interleavedOverlap points (coeffs c) (coeffs q) (fun h => ne (coeffs.injective h))
      _ (fun i hi => by simpa only [← encoded] using memAgree.mp hi)
  have hadd : radius n a + (loss : ℝ) / n = radius n (a - loss) := by
    have lossLe : loss ≤ a := by omega
    unfold radius
    rw [← add_div, Nat.cast_sub ha, Nat.cast_sub (show a - loss ≤ n by omega), Nat.cast_sub lossLe]
    ring
  have hdmin : R.LtMinDist (radius n a + loss / n) := by
    rw [hadd]
    intro c q ne
    have overlap := short c q ne
    have count := distanceCount (R.enc c) (R.enc q)
    have h : n - (a - loss) < (diffRows (R.enc c) (R.enc q)).card := by omega
    rw [radius, relDistRows]
    apply (div_lt_div_iff_of_pos_right (show (0 : ℝ) < n by positivity)).mpr
    exact_mod_cast h
  have hMca : R.MCAError R.allPairs (radius n a) 0 (bound / Fintype.card F) := by
    have mca := mcaOfExact R a bound (by simpa using hn) (by simpa using ha)
    simp only [Fintype.card_fin] at mca
    apply mca
    intro f g
    obtain ⟨except, count, exactAt⟩ :=
      exactInterleaved points f g hd hdn hm gap mcaBudget
    refine ⟨except, count.le, ?_⟩
    intro z hz c S enough agrees
    obtain ⟨lo, hi, same⟩ := exactAt z hz (coeffs c) S enough (by
      intro i hi
      rw [← encoded, agrees i hi, fold])
    refine ⟨coeffs.symm lo, coeffs.symm hi, Set.mem_univ _, ?_⟩
    intro i hi
    rw [encoded, encoded, coeffs.apply_symm_apply, coeffs.apply_symm_apply]
    exact ⟨(same i hi).1.symm, (same i hi).2.symm⟩
  have hList : R.ListDecodable (radius n a) cap := fun word =>
    listCount hn hrows (by omega) ha listPos listBudget R.enc word short
  have hPair : R.ListDecodable₂ (radius n a + loss / n) cap := by
    rw [hadd]
    intro f g
    apply listCount hn hrows hfirst (by omega : a - loss ≤ n) listPos listBudget
    intro c q ne
    have alt : c.1 ≠ q.1 ∨ c.2 ≠ q.2 := by
      by_contra! h
      exact ne (Prod.ext h.1 h.2)
    rcases alt with left | right
    · apply (card_le_card ?_).trans (short _ _ left)
      exact fun _ hi => memAgree.mpr (congrArg Prod.fst (memAgree.mp hi))
    · apply (card_le_card ?_).trans (short _ _ right)
      exact fun _ hi => memAgree.mpr (congrArg Prod.snd (memAgree.mp hi))
  have result := exceptionalCount R u v a loss cap bound zeroCount cutoff line cut
    (by simpa only [Fintype.card_fin] using lineBound (loss := loss) hn hrows (by omega : first ≤ a))
    (by simpa using hList) (by simpa using hPair) (by simpa using hdmin)
    (by simpa using hMca) zero bad (by simpa using inside)
  exact result

#print axioms zeroEvader
#print axioms deepForCode

end

end HinokiBEEPCode
