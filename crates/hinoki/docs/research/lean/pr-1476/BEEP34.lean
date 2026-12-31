import BEEP.Scalar.Theorem

/-!
Count form of the published BEEP Theorem 3.4(2), using the integer
cutoff and denominator used in `Dkt26Fold.deepError`. The row type can
be a subtype of defined positions. The radius is measured on that
subtype, while the certified upper bound on the line length can use
the original length of the code.
-/

namespace HinokiBEEP34

open BEEP.Scalar Finset

noncomputable section

def radius (n agreement : ℕ) : ℝ := ((n - agreement : ℕ) : ℝ) / n

theorem radiusAgreement {n agreement : ℕ} (hn : 0 < n) (ha : agreement ≤ n) :
    (1 - radius n agreement) * n = (agreement : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  unfold radius
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hnR, Nat.cast_sub ha]
  ring

theorem lineBound {n rows agreement first loss : ℕ} (hn : 0 < n)
    (hnr : n ≤ rows) (hag : first ≤ agreement) :
    boundN n (radius n agreement) loss ≤
      (max 2 (1 + (rows - first + loss) / (loss + 1)) : ℕ) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have product : radius n agreement * n = ((n - agreement : ℕ) : ℝ) := by
    simp [radius, hnR]
  have hsub : n - agreement ≤ rows - first := by omega
  have hd : (rows - first + loss) % (loss + 1) ≤ loss := by
    have := Nat.mod_lt (rows - first + loss) (show 0 < loss + 1 by omega)
    omega
  have hv := Nat.mod_add_div (rows - first + loss) (loss + 1)
  have hceil : n - agreement ≤ (rows - first + loss) / (loss + 1) * (loss + 1) := by
    rw [Nat.mul_comm _ (loss + 1)]
    omega
  have div : ((n - agreement : ℕ) : ℝ) / ((loss : ℝ) + 1) ≤
      (((rows - first + loss) / (loss + 1) : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hceil
  simp only [boundN, product, Nat.cast_max, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact max_le_max le_rfl (add_le_add_right div 1)

variable {F A ι κ Z : Type*} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
  [Fintype ι] [Fintype κ] [Fintype Z]

/-- Full agreement of a consistent folded candidate witnesses the
    paper's event if the prior constrained code has no eligible pair. -/
theorem pretenderOfDoomed (R : Setup F A κ ι Z) (u v : ι → A)
    (agreement loss : ℕ) (rows : Finset ι) (α : F) (c : κ → F) (ctt : R.Constraint)
    (near : agreement ≤ rows.card) (nonempty : 0 < Fintype.card ι)
    (agrees : ∀ i ∈ rows, R.enc c i = R.fold u v α i) (consistent : R.Consistent ctt α c)
    (doomed : ∀ subset : Finset ι, agreement - loss ≤ subset.card →
      ¬ R.CA u v (R.constrainedCode ctt) subset) :
    R.DeepMCABad u v (radius (Fintype.card ι) agreement) loss ctt α := by
  have size := near.trans (Finset.card_le_univ rows)
  apply (R.deepMCABad_iff u v _ loss ctt α).mpr
  refine ⟨c, ⟨rows, ?_, agrees, ?_⟩, consistent⟩
  · rw [radiusAgreement nonempty size]
    exact_mod_cast near
  · rintro ⟨subset, _, enough, ca⟩
    exact doomed subset (by omega) ca

omit [Fintype κ] [Fintype Z] in
/-- Exact correlated agreement may be supplied by an exceptional set
    covering every candidate and every subset for the same two words. -/
theorem mcaOfExact (R : Setup F A κ ι Z) (agreement bound : ℕ)
    (hn : 0 < Fintype.card ι) (ha : agreement ≤ Fintype.card ι)
    (exactAgreement : ∀ u v : ι → A, ∃ except : Finset F, except.card ≤ bound ∧
      ∀ α ∉ except, ∀ c rows, agreement ≤ rows.card →
        (∀ i ∈ rows, R.enc c i = R.fold u v α i) → R.CA u v R.allPairs rows) :
    R.MCAError R.allPairs (radius (Fintype.card ι) agreement) 0 (bound / Fintype.card F) := by
  classical
  intro u v
  obtain ⟨except, count, h⟩ := exactAgreement u v
  have sub : (univ.filter fun α => R.MCABad u v R.allPairs
      (radius (Fintype.card ι) agreement) 0 α) ⊆ except := by
    intro α mem
    by_contra outside
    obtain ⟨c, rows, near, agrees, no⟩ := (mem_filter.mp mem).2
    rw [radiusAgreement hn ha] at near
    exact no ⟨rows, Subset.rfl, by simp, h α outside c rows (by exact_mod_cast near) agrees⟩
  have hF : (Fintype.card F : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hF]
  exact_mod_cast (card_le_card sub).trans count

/-- A seed is exceptional as soon as any of its replies attains the
    cutoff. The reply-indexed model events need only imply the paper's
    bad-challenge event for the corresponding constraint. -/
theorem replyCutoff {Reply : Type*} (R : Setup F A κ ι Z) (u v : ι → A)
    (δ : ℝ) (loss cutoff : ℕ) (z : Z) (bad : Reply → Finset F)
    (constraint : Reply → R.Constraint) (seed : ∀ b, (constraint b).z = z)
    (refines : ∀ b α, α ∈ bad b → R.DeepMCABad u v δ loss (constraint b) α)
    (exceptional : ∃ b, cutoff ≤ (bad b).card) : cutoff ≤ R.maxDeepBad u v δ loss z := by
  classical
  obtain ⟨b, hb⟩ := exceptional
  apply (R.le_maxDeepBad_iff u v δ loss z cutoff).mpr
  refine ⟨constraint b, seed b, hb.trans (card_le_card ?_)⟩
  exact fun α hα => mem_filter.mpr ⟨mem_univ _, refines b α hα⟩

/-- Apply BEEP to the maximum over all replies, from an MCA bound at
    zero agreement loss. A count of modeled exceptional draws can be
    used on the left once it is bounded by the published event. -/
theorem exceptionalCount [Nonempty Z] (R : Setup F A κ ι Z) (u v : ι → A)
    (agreement loss cap mca zeroCount cutoff line : ℕ)
    (below : line < cutoff)
    (lineUpper : boundN (Fintype.card ι) (radius (Fintype.card ι) agreement) loss ≤ (line : ℝ))
    (hList : R.ListDecodable (radius (Fintype.card ι) agreement) cap)
    (hPair : R.ListDecodable₂ (radius (Fintype.card ι) agreement + loss / Fintype.card ι) cap)
    (hDistance : R.LtMinDist (radius (Fintype.card ι) agreement + loss / Fintype.card ι))
    (hMca : R.MCAError R.allPairs (radius (Fintype.card ι) agreement) 0 (mca / Fintype.card F))
    (hZero : R.IsErrorBound (zeroCount / Fintype.card Z))
    (bad : Finset Z) (inside : ∀ z ∈ bad,
      cutoff + 2 * cap ≤ R.maxDeepBad u v (radius (Fintype.card ι) agreement) loss z) :
    (cutoff * (cutoff - 1) * (cutoff - line) * Fintype.card Z) * bad.card ≤
      ((mca * cap) ^ 3 * zeroCount) * Fintype.card Z := by
  let δ := radius (Fintype.card ι) agreement
  let N := boundN (Fintype.card ι) δ loss
  have δpos : 0 ≤ δ := by dsimp [δ, radius]; positivity
  have n2 : 2 ≤ N := le_max_left ..
  have lc : (line : ℝ) + 1 ≤ (cutoff : ℝ) := by exact_mod_cast below
  have ht : N + 1 ≤ cutoff := by linarith
  have hc : (0 : ℝ) < cutoff := by linarith
  have hc1 : (0 : ℝ) < cutoff - 1 := by linarith
  have hcl : (0 : ℝ) < cutoff - (line : ℝ) := by linarith
  have hN : (0 : ℝ) < cutoff - N := by linarith
  have hF : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  have upper := R.main_thm_mca u v δpos loss cap cap (cutoff : ℝ) hList
    (R.mcaError_of_zero R.allPairs δ loss hMca) hDistance hPair hZero ht
  have sub : bad ⊆ univ.filter (fun z =>
      (cutoff : ℝ) + 2 * cap ≤ (R.maxDeepBad u v δ loss z : ℝ)) := by
    intro z hz
    apply mem_filter.mpr
    exact ⟨mem_univ _, by exact_mod_cast inside z hz⟩
  have frac : (bad.card : ℝ) / Fintype.card Z ≤
      ((mca : ℝ) * cap) ^ 3 * (zeroCount / Fintype.card Z) /
        (cutoff * (cutoff - 1) * (cutoff - N)) := by
    have hcard : (bad.card : ℝ) ≤ ((univ.filter (fun z =>
        (cutoff : ℝ) + 2 * cap ≤ (R.maxDeepBad u v δ loss z : ℝ))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card sub)
    have trans := (div_le_div_of_nonneg_right hcard hZ.le).trans upper
    simpa [N, div_mul_cancel₀ _ hF] using trans
  have denLe : (cutoff : ℝ) * (cutoff - 1) * (cutoff - (line : ℝ)) ≤
      cutoff * (cutoff - 1) * (cutoff - N) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left lineUpper _) (mul_nonneg hc.le hc1.le)
  let den : ℝ := cutoff * (cutoff - 1) * (cutoff - (line : ℝ))
  have denPos : 0 < den := mul_pos (mul_pos hc hc1) hcl
  have fixed := frac.trans (div_le_div_of_nonneg_left (by positivity) denPos denLe)
  have rewrite : ((mca : ℝ) * cap) ^ 3 * (zeroCount / Fintype.card Z) / den =
      (((mca : ℝ) * cap) ^ 3 * zeroCount / den) / Fintype.card Z := by
    rw [mul_div_assoc, div_div, div_div, mul_comm den]
    exact (mul_div_assoc _ _ _).symm
  rw [rewrite] at fixed
  have rearrange := (le_div_iff₀ denPos).mp ((div_le_div_iff_of_pos_right hZ).mp fixed)
  have hn1 : 1 ≤ cutoff := by omega
  have hnLine : line ≤ cutoff := below.le
  have natural : bad.card * (cutoff * (cutoff - 1) * (cutoff - line)) ≤
      (mca * cap) ^ 3 * zeroCount := by
    change (bad.card : ℝ) * (cutoff * (cutoff - 1) * (cutoff - (line : ℝ))) ≤ _ at rearrange
    exact_mod_cast rearrange
  exact (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    Nat.mul_le_mul_right (Fintype.card Z) natural)

/-- Every reply to the same good draw uses the same fold budget. -/
theorem afterGoodDraw (R : Setup F A κ ι Z) (u v : ι → A) (δ : ℝ) (loss cutoff cap : ℕ)
    (ctt : R.Constraint) (good : R.maxDeepBad u v δ loss ctt.z < cutoff + 2 * cap) :
    (R.deepBadChallenges u v δ loss ctt).card ≤ cutoff + 2 * cap - 1 := by
  have bound := R.fold_challenge_le u v δ loss ctt (cutoff + 2 * cap) good
  have hF : (0 : ℝ) < Fintype.card F := by positivity
  have count := (div_le_div_iff_of_pos_right hF).mp bound
  have hReal : ((R.deepBadChallenges u v δ loss ctt).card : ℝ) + 1 ≤ cutoff + 2 * cap := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at count
    linarith only [count]
  have h : (R.deepBadChallenges u v δ loss ctt).card + 1 ≤ cutoff + 2 * cap := by
    exact_mod_cast hReal
  omega

#print axioms lineBound
#print axioms pretenderOfDoomed
#print axioms mcaOfExact
#print axioms replyCutoff
#print axioms exceptionalCount
#print axioms afterGoodDraw

end

end HinokiBEEP34
