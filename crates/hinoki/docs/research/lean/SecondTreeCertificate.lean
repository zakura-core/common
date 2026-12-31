import SecondTreeHiding

/-!
# The paired rank certificate for the wide fixed BEEP layout

Model the independent pad words and the folds at fixed public challenges.
Construct the two families of pad columns and derive the base rank from
the opened rows and the final folded coefficients.
-/

namespace Hinoki.SecondTreeHiding

open Polynomial LinearMap Module

variable {K : Type*} [Field K]

section BinaryFolds

/-- Scalar form of `interpolate` in the binary field. -/
def bindPair (x lo hi : K) : K := lo + x * (hi + lo)

theorem bindPairWeighted (binary : ∀ a : K, a + a = 0) (x lo hi : K) :
    bindPair x lo hi = (1 - x) * lo + x * hi := by
  have zero : x * (lo + lo) = x * 0 := congrArg (x * ·) (binary lo)
  rw [mul_add, mul_zero] at zero
  calc
    _ = (1 - x) * lo + x * hi + (x * lo + x * lo) := by unfold bindPair; ring
    _ = _ := by rw [zero, add_zero]

/-- At each depth `bind_low` contracts adjacent pairs of the previous vector. -/
def bindLow (x : ℕ → K) (word : ℕ → K) : ℕ → ℕ → K
  | 0, group => word group
  | n + 1, group =>
    bindPair (x n) (bindLow x word n (2 * group)) (bindLow x word n (2 * group + 1))

/-- The order produced by appending the new high half in `equality_table`. -/
def equalityWeight (x : ℕ → K) : ℕ → ℕ → K
  | 0, _ => 1
  | n + 1, j =>
    if j < 2 ^ n then (1 - x n) * equalityWeight x n j
    else x n * equalityWeight x n (j - 2 ^ n)

theorem equalityWeightStep (binary : ∀ a : K, a + a = 0) (x a : K) :
    (1 - x) * a = a + a * x := by
  simpa [bindPair, add_zero, mul_zero, mul_comm x a] using (bindPairWeighted binary x a 0).symm

/-- A contraction through all fold challenges is the dot product against
the equality table, with entries in the original consecutive group. -/
theorem bindLowDot (binary : ∀ a : K, a + a = 0) (x word : ℕ → K) (n group : ℕ) :
    bindLow x word n group =
      ∑ j ∈ Finset.range (2 ^ n), equalityWeight x n j * word (group * 2 ^ n + j) := by
  induction n generalizing group with
  | zero => simp [bindLow, equalityWeight]
  | succ n ih =>
    rw [bindLow, bindPairWeighted binary, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have address : 2 * (group * 2 ^ n) + j = group * (2 ^ n + 2 ^ n) + j := by ring
      simp only [equalityWeight, if_pos (Finset.mem_range.mp hj), address, mul_assoc]
    · apply Finset.sum_congr rfl
      intro j _
      have upper : ¬ 2 ^ n + j < 2 ^ n := by omega
      have address : (2 * group + 1) * 2 ^ n + j = group * (2 ^ n + 2 ^ n) + (2 ^ n + j) := by
        ring
      simp only [equalityWeight, if_neg upper, Nat.add_sub_cancel_left, address, mul_assoc]

theorem equalityWeightSum (x : ℕ → K) (n : ℕ) :
    (∑ j ∈ Finset.range (2 ^ n), equalityWeight x n j) = 1 := by
  induction n with
  | zero => simp [equalityWeight]
  | succ n ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    have lower : (∑ j ∈ Finset.range (2 ^ n), equalityWeight x (n + 1) j) = 1 - x n := by
      calc
        _ = (1 - x n) * ∑ j ∈ Finset.range (2 ^ n), equalityWeight x n j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [equalityWeight, if_pos (Finset.mem_range.mp hj)]
        _ = _ := by rw [ih, mul_one]
    have upper : (∑ j ∈ Finset.range (2 ^ n), equalityWeight x (n + 1) (2 ^ n + j)) = x n := by
      calc
        _ = x n * ∑ j ∈ Finset.range (2 ^ n), equalityWeight x n j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [equalityWeight, if_neg (by omega), Nat.add_sub_cancel_left]
        _ = _ := by rw [ih, mul_one]
    rw [lower, upper]
    ring

theorem equalityWeightLast (x : ℕ → K) (n : ℕ) :
    equalityWeight x n (2 ^ n - 1) = ∏ j ∈ Finset.range n, x j := by
  induction n with
  | zero => simp [equalityWeight]
  | succ n ih =>
    have positive : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    rw [pow_succ, Nat.mul_two, equalityWeight, if_neg (by omega)]
    have upper : 2 ^ n + 2 ^ n - 1 - 2 ^ n = 2 ^ n - 1 := by omega
    rw [upper, ih, Finset.prod_range_succ, mul_comm]

/-- The two four-challenge folds for the fixed 16 × 16 placement. -/
def weights16 (x : ℕ → K) (j : Fin 16) : K := equalityWeight x 4 j.val

theorem bindLowFour (binary : ∀ a : K, a + a = 0) (x word : ℕ → K) (group : ℕ) :
    bindLow x word 4 group = ∑ j, weights16 x j * word (group * 16 + j.val) := by
  rw [bindLowDot binary]
  exact (Fin.sum_univ_eq_sum_range (fun j => equalityWeight x 4 j * word (group * 16 + j)) 16).symm

theorem weights16Sum (x : ℕ → K) : ∑ j, weights16 x j = 1 := by
  simpa only [weights16, Fin.sum_univ_eq_sum_range] using equalityWeightSum x 4

theorem weights16Pivot (x : ℕ → K) (nonzero : ∀ i < 4, x i ≠ 0) : weights16 x 15 ≠ 0 := by
  change equalityWeight x 4 (2 ^ 4 - 1) ≠ 0
  rw [equalityWeightLast]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => nonzero i (Finset.mem_range.mp hi)

end BinaryFolds

/-- Independent field words in the wide fixed layout: 80 reserved groups,
112 home-group pivots, and one slot per copied pad. Unused copy slots are
ignored by the mask. Groups count consecutive runs of 16 words. -/
abbrev PadWords (K : Type*) :=
  (Fin 80 → Fin 16 → K) × (Fin 112 → K) × (Fin 1680 → K)

private def unpackPads (raw : Fin 3072 → K) : PadWords K :=
  (fun group slot => raw ⟨16 * group.val + slot.val, by
    have := group.isLt
    have := slot.isLt
    omega⟩,
  fun group => raw ⟨1280 + 16 * group.val + 15, by have := group.isLt; omega⟩,
  fun copy => raw ⟨home copy.val, by
    have := copy.isLt
    unfold home
    omega⟩)

private def packPads (pad : PadWords K) (word : Fin 3072) : K :=
  if reserved : word.val < 1280 then
    pad.1 ⟨word.val / 16, by omega⟩ ⟨word.val % 16, by omega⟩
  else
    let group := (word.val - 1280) / 16
    let slot := (word.val - 1280) % 16
    if pivot : slot = 15 then pad.2.1 ⟨group, by have := word.isLt; omega⟩
    else pad.2.2 ⟨group * 15 + slot, by
      have := word.isLt
      dsimp [group, slot] at *
      omega⟩

/-- All 3,072 raw random words are independent coordinates of the model.
The copy indices use `home`, and the unused copies are masked separately. -/
def rawPadEquiv : (Fin 3072 → K) ≃ PadWords K where
  toFun := unpackPads
  invFun := packPads
  left_inv raw := by
    funext word
    by_cases h : word.val < 1280
    · simp only [packPads, dif_pos h, unpackPads]
      congr 1
      exact Fin.ext (Nat.div_add_mod word.val 16)
    · simp only [packPads, dif_neg h]
      let group := (word.val - 1280) / 16
      let slot := (word.val - 1280) % 16
      have splitWord : 1280 + 16 * group + slot = word.val := by
        have := Nat.div_add_mod (word.val - 1280) 16
        dsimp [group, slot]
        omega
      change dite (slot = 15) _ _ = _
      split_ifs with pivot
      · change raw ⟨1280 + 16 * group + 15, _⟩ = raw word
        apply congrArg raw
        apply Fin.ext
        change 1280 + 16 * group + 15 = word.val
        omega
      · change raw ⟨home (group * 15 + slot), _⟩ = raw word
        have below : slot < 15 := by dsimp [slot] at *; omega
        have quotient : (group * 15 + slot) / 15 = group := by omega
        have remainder : (group * 15 + slot) % 15 = slot := by omega
        have address : home (group * 15 + slot) = word.val := by
          rw [home, quotient, remainder, Nat.mul_comm group, splitWord]
        exact congrArg raw (Fin.ext address)
  right_inv pad := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext group slot
      have hg := group.isLt
      have hs := slot.isLt
      have reserved : 16 * group.val + slot.val < 1280 := by omega
      have quotient : (16 * group.val + slot.val) / 16 = group.val := by omega
      have remainder : (16 * group.val + slot.val) % 16 = slot.val := by omega
      simp only [unpackPads, packPads, dif_pos reserved]
      exact congrArg₂ pad.1 (Fin.ext quotient) (Fin.ext remainder)
    · funext group
      have nonreserved : ¬ 1280 + 16 * group.val + 15 < 1280 := by omega
      have quotient : (1280 + 16 * group.val + 15 - 1280) / 16 = group.val := by omega
      have remainder : (1280 + 16 * group.val + 15 - 1280) % 16 = 15 := by omega
      simp only [unpackPads, packPads, dif_neg nonreserved, remainder]
      exact congrArg pad.2.1 (Fin.ext quotient)
    · funext copy
      have nonreserved : ¬ home copy.val < 1280 := by unfold home; omega
      have quotient : (home copy.val - 1280) / 16 = copy.val / 15 := by unfold home; omega
      have remainder : (home copy.val - 1280) % 16 = copy.val % 15 := by unfold home; omega
      have homeSlot : ¬ copy.val % 15 = 15 := by omega
      simp only [unpackPads, packPads, dif_neg nonreserved, remainder, dif_neg homeSlot]
      apply congrArg pad.2.2
      apply Fin.ext
      change (home copy.val - 1280) / 16 * 15 + copy.val % 15 = copy.val
      rw [quotient, Nat.mul_comm, Nat.div_add_mod]

private def copyWord (occupied copy : ℕ) : PadWords K →ₗ[K] K :=
  if used : copy < 1216 + (occupied - 88) ∧ copy < 1680 then
    (LinearMap.proj ⟨copy, used.2⟩).comp
      ((LinearMap.snd K (Fin 112 → K) _).comp (LinearMap.snd K (Fin 80 → Fin 16 → K) _))
  else 0

/-- Index of the copied pad for a data group in the 16 × 16 layout. -/
def dataGroupCopy (group : ℕ) : ℕ :=
  if group < 1408 then group - 192 else 1216 + (group / 16 - 88)

/-- The mask difference at a physical word. The first 192 groups supply the
reserved words, pivots and homes. The next groups use lane pads up to block
88 and then one shared pad per occupied block. -/
def maskedPadWord (occupied group : ℕ) (slot : Fin 16) : PadWords K →ₗ[K] K :=
  if reserved : group < 80 then
    ((LinearMap.proj slot).comp (LinearMap.proj ⟨group, reserved⟩)).comp
      (LinearMap.fst K (Fin 80 → Fin 16 → K) _)
  else if homes : group < 192 then
    if slot.val = 15 then
      (LinearMap.proj ⟨group - 80, by omega⟩).comp
        ((LinearMap.fst K (Fin 112 → K) _).comp (LinearMap.snd K (Fin 80 → Fin 16 → K) _))
    else copyWord occupied ((group - 80) * 15 + slot.val)
  else if group < occupied * 16 then
    copyWord occupied (dataGroupCopy group)
  else 0

/-- An occupied group has an in-range home if all copies fit the layout. -/
theorem dataGroupCopyValid (occupied group : ℕ) (capacity : 1216 + (occupied - 88) ≤ 1680)
    (inData : group < occupied * 16) : dataGroupCopy group < 1680 := by
  unfold dataGroupCopy
  split_ifs <;> omega

theorem copyHomeBound (copy : ℕ) (valid : copy < 1680) : home copy < 3072 := by
  unfold home
  omega

theorem copyHomeInjective : Function.Injective home := by
  intro a b same
  have quotient (i : ℕ) : home i / 16 = 80 + i / 15 := by unfold home; omega
  have slot (i : ℕ) : home i % 16 = i % 15 := by unfold home; omega
  have high : home a / 16 = home b / 16 := congrArg (· / 16) same
  have low : home a % 16 = home b % 16 := congrArg (· % 16) same
  rw [quotient, quotient] at high
  rw [slot, slot] at low
  omega

/-- The masked variation at a copied data word equals the variation
at its home. This is the cancellation used by the extended weights. -/
theorem maskedDataPadMatchesHome (occupied group : ℕ) (slot : Fin 16)
    (inData : 192 ≤ group) (inRange : group < occupied * 16)
    (valid : dataGroupCopy group < 1680) :
    maskedPadWord (K := K) occupied group slot =
      maskedPadWord occupied (home (dataGroupCopy group) / 16)
        ⟨home (dataGroupCopy group) % 16, by omega⟩ := by
  let copy := dataGroupCopy group
  have address : home copy = (80 + copy / 15) * 16 + copy % 15 := by
    simp only [home]
    omega
  have quotient : home copy / 16 = 80 + copy / 15 := by omega
  have slotIndex : home copy % 16 = copy % 15 := by omega
  have top : 80 + copy / 15 < 192 := by change copy < 1680 at valid; omega
  have index : (80 + copy / 15 - 80) * 15 + copy % 15 = copy := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.div_add_mod]
  change maskedPadWord occupied group slot =
    maskedPadWord occupied (home copy / 16) ⟨home copy % 16, by omega⟩
  simp only [maskedPadWord, dif_neg (show ¬ group < 80 by omega), dif_neg (not_lt.mpr inData),
    if_pos inRange, quotient, slotIndex, dif_neg (show ¬ 80 + copy / 15 < 80 by omega),
    dif_pos top, if_neg (show copy % 15 ≠ 15 by omega), index, copy]

/-- Second-code coefficients obtained by folding the masked pad words. -/
noncomputable def foldedPadWord (occupied : ℕ) (weight : Fin 16 → K) (group : ℕ) :
    PadWords K →ₗ[K] K :=
  ∑ j, weight j • maskedPadWord occupied group j

theorem foldedPadBind (binary : ∀ a : K, a + a = 0) (occupied : ℕ)
    (x : ℕ → K) (pad : PadWords K) (group : ℕ) :
    bindLow x (fun word => maskedPadWord occupied (word / 16) ⟨word % 16, by omega⟩ pad)
      4 group = foldedPadWord occupied (weights16 x) group pad := by
  rw [bindLowFour binary, foldedPadWord, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have bound := j.isLt
  have quotient : (group * 16 + j.val) / 16 = group := by omega
  have remainder : (group * 16 + j.val) % 16 = j.val := by omega
  have slot : (⟨(group * 16 + j.val) % 16, by omega⟩ : Fin 16) = j := Fin.ext remainder
  simp only [quotient, slot, LinearMap.smul_apply, smul_eq_mul]

private noncomputable def reservedGroup (weight : Fin 16 → K) :
    (Fin 15 → K) →ₗ[K] (Fin 16 → K) :=
  LinearMap.pi fun slot =>
    if h : slot.val < 15 then LinearMap.proj ⟨slot.val, h⟩
    else -(weight 15)⁻¹ • ∑ j : Fin 15, weight j.castSucc • LinearMap.proj j

/-- Directions inside the 80 reserved groups. The last word cancels the
first fold in each group, and no copied pad is changed. -/
noncomputable def reservedPadMap (weight : Fin 16 → K) :
    (Fin 80 → Fin 15 → K) →ₗ[K] PadWords K :=
  (LinearMap.pi fun group : Fin 80 => (reservedGroup weight).comp (LinearMap.proj group)).prod 0

/-- Reserved directions are invisible in the entire first-folded message. -/
theorem reservedPadFold (occupied : ℕ) (weight : Fin 16 → K) (pivot : weight 15 ≠ 0)
    (direction : Fin 80 → Fin 15 → K) (group : ℕ) :
    foldedPadWord occupied weight group (reservedPadMap weight direction) = 0 := by
  by_cases reserved : group < 80
  · let row : Fin 15 → K := direction ⟨group, reserved⟩
    let known := ∑ j : Fin 15, weight j.castSucc * row j
    have read (slot : Fin 16) :
        maskedPadWord occupied group slot (reservedPadMap weight direction) =
          if h : slot.val < 15 then row ⟨slot.val, h⟩ else -(weight 15)⁻¹ * known := by
      rw [maskedPadWord, dif_pos reserved]
      change reservedGroup weight row slot = _
      by_cases h : slot.val < 15 <;>
        simp [reservedGroup, h, known, LinearMap.sum_apply]
    have low (j : Fin 15) :
        maskedPadWord occupied group j.castSucc (reservedPadMap weight direction) = row j := by
      rw [read, dif_pos (show j.castSucc.val < 15 from j.isLt)]
      rfl
    have last : maskedPadWord occupied group (Fin.last 15) (reservedPadMap weight direction) =
        -(weight 15)⁻¹ * known := by
      have out : ¬ (Fin.last 15).val < 15 := Nat.lt_irrefl _
      exact (read (Fin.last 15)).trans (dif_neg out)
    rw [foldedPadWord, LinearMap.sum_apply, Fin.sum_univ_castSucc]
    simp only [LinearMap.smul_apply, smul_eq_mul, low, last]
    have inverse : weight (Fin.last 15) * -(weight 15)⁻¹ = -1 := by
      change weight 15 * -(weight 15)⁻¹ = -1
      rw [mul_neg, mul_inv_cancel₀ pivot]
    change known + weight (Fin.last 15) * (-(weight 15)⁻¹ * known) = 0
    rw [← mul_assoc, inverse, neg_one_mul, add_neg_cancel]
  · have copyZero (i : ℕ) : copyWord occupied i (reservedPadMap weight direction) = 0 := by
      rw [copyWord]
      split_ifs <;> rfl
    have other (slot : Fin 16) :
        maskedPadWord occupied group slot (reservedPadMap weight direction) = 0 := by
      rw [maskedPadWord, dif_neg reserved]
      split_ifs <;> first | exact copyZero _ | rfl
    simp only [foldedPadWord, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, other,
      mul_zero, Finset.sum_const_zero]

private def prefixPads (weight : Fin 16 → K) (target : ℕ → ℕ → K) : PadWords K :=
  (fun group slot =>
    if slot.val = 15 then target (group.val / 16) (group.val % 16) / weight 15 else 0,
    fun group =>
      let known := ∑ j : Fin 15, weight j.castSucc * copyVariation target (group.val * 15 + j.val)
      (target ((group.val + 80) / 16) ((group.val + 80) % 16) - known) / weight 15,
    fun j => copyVariation target j.val)

private def targetEntry (block lane : ℕ) : (ℕ → ℕ → K) →ₗ[K] K where
  toFun target := target block lane
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def copyTarget (i : ℕ) : (ℕ → ℕ → K) →ₗ[K] K :=
  if i < 1216 then targetEntry (12 + i / 16) (i % 16) else 0

private noncomputable def prefixPadsMap (weight : Fin 16 → K) :
    (ℕ → ℕ → K) →ₗ[K] PadWords K :=
  (LinearMap.pi fun group : Fin 80 => LinearMap.pi fun slot : Fin 16 =>
    if slot.val = 15 then (weight 15)⁻¹ • targetEntry (group.val / 16) (group.val % 16)
    else 0).prod
    ((LinearMap.pi fun group : Fin 112 => (weight 15)⁻¹ •
      (targetEntry ((group.val + 80) / 16) ((group.val + 80) % 16) -
        ∑ j : Fin 15, weight j.castSucc • copyTarget (group.val * 15 + j.val))).prod
      (LinearMap.pi fun copy : Fin 1680 => copyTarget copy.val))

private theorem copyTargetApply (i : ℕ) (target : ℕ → ℕ → K) :
    copyTarget i target = copyVariation target i := by
  by_cases h : i < 1216 <;> simp [copyTarget, copyVariation, targetEntry, h]

private theorem prefixPadsMapApply (weight : Fin 16 → K) (target : ℕ → ℕ → K) :
    prefixPadsMap weight target = prefixPads weight target := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext group slot
    change (if slot.val = 15 then (weight 15)⁻¹ • targetEntry (group.val / 16) (group.val % 16)
      else 0) target = _
    by_cases h : slot.val = 15
    · simp [prefixPads, h, targetEntry, div_eq_mul_inv, mul_comm]
    · simp [prefixPads, h]
  · funext group
    change ((weight 15)⁻¹ •
      (targetEntry ((group.val + 80) / 16) ((group.val + 80) % 16) -
        ∑ j : Fin 15, weight j.castSucc • copyTarget (group.val * 15 + j.val)) :
        (ℕ → ℕ → K) →ₗ[K] K) target = _
    simp only [prefixPads, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply,
      LinearMap.sum_apply, copyTargetApply, targetEntry, LinearMap.coe_mk, AddHom.coe_mk,
      div_eq_mul_inv]
    rw [mul_comm]
  · funext copy
    exact copyTargetApply copy.val target

private theorem copyWordPrefix (occupied copy : ℕ)
    (weight : Fin 16 → K) (target : ℕ → ℕ → K) :
    copyWord occupied copy (prefixPads weight target) = copyVariation target copy := by
  unfold copyWord
  split_ifs with used
  · rfl
  · have beyond : ¬ copy < 1216 := by omega
    simp [copyVariation, beyond]

/-- The earlier coefficient lift is realized on the independent pad words.
The copied homes and adjustable last words are selected before encoding. -/
theorem foldedPadLift (occupied : ℕ) (fit : 88 ≤ occupied)
    (weight : Fin 16 → K) (target : ℕ → ℕ → K) (block : ℕ) (lane : Fin 16) :
    foldedPadWord occupied weight (16 * block + lane.val) (prefixPads weight target) =
      padLift weight target block lane.val := by
  let group := 16 * block + lane.val
  change foldedPadWord occupied weight group (prefixPads weight target) = _
  have quotient : group / 16 = block := by have := lane.isLt; omega
  have remainder : group % 16 = lane.val := by have := lane.isLt; omega
  have groupBlock (n : ℕ) : group < 16 * n ↔ block < n := by
    have := lane.isLt
    omega
  unfold foldedPadWord
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  by_cases reserved : group < 80
  · have hb : block < 5 := (groupBlock 5).mp reserved
    rw [padLift, if_pos (by omega), Fin.sum_univ_castSucc]
    simp only [maskedPadWord, dif_pos reserved, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.fst_apply]
    have low (j : Fin 15) : ¬ j.castSucc.val = 15 := Nat.ne_of_lt j.isLt
    simp only [prefixPads, low, Fin.val_last, if_false, if_true, mul_zero,
      Finset.sum_const_zero, zero_add, quotient, remainder, homeVariation, if_pos hb, sub_zero]
    rfl
  · by_cases homes : group < 192
    · have h5 : ¬ block < 5 := fun h => reserved ((groupBlock 5).mpr h)
      have h12 : block < 12 := (groupBlock 12).mp homes
      have index : group - 80 + 80 = group := by omega
      rw [padLift, if_pos h12, Fin.sum_univ_castSucc]
      have low (j : Fin 15) : ¬ j.castSucc.val = 15 := Nat.ne_of_lt j.isLt
      simp only [maskedPadWord, dif_neg reserved, dif_pos homes, Fin.val_last, low, if_false,
        if_true, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, copyWordPrefix occupied, homeVariation, if_neg h5]
      simp only [prefixPads, index, quotient, remainder, group, Fin.val_castSucc]
      rfl
    · have h12 : ¬ block < 12 := fun h => homes ((groupBlock 12).mpr h)
      rw [padLift, if_neg h12]
      by_cases active : group < occupied * 16
      · have early : group < 1408 ↔ block < 88 := groupBlock 88
        have address : group - 192 = 16 * (block - 12) + lane.val := by omega
        simp only [maskedPadWord, dif_neg reserved, dif_neg homes, if_pos active,
          dataGroupCopy, copyWordPrefix occupied, early, address, quotient]
      · have later : ¬ block < 88 := by
          intro h
          apply active
          rw [Nat.mul_comm]
          exact (groupBlock occupied).mpr (h.trans_le fit)
        have unused : ¬ 1216 + (block - 88) < 1216 := by omega
        simp only [maskedPadWord, dif_neg reserved, dif_neg homes, if_neg active, if_neg later,
          copyVariation, if_neg unused, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Evaluation of one second-tree row as a linear map on the original pads. -/
noncomputable def secondPadRow (x : ℕ → K) (log rate occupied : ℕ)
    (firstWeight : Fin 16 → K) (position : ℕ) : PadWords K →ₗ[K] (Fin 16 → K) :=
  LinearMap.pi fun lane => ∑ b ∈ Finset.range (2 ^ log),
    (novel x log b).eval (rowOffset x (log + rate) position) •
      foldedPadWord occupied firstWeight (16 * b + lane.val)

/-- The polynomial description of a row on the original pad coordinates. -/
theorem secondPadRowPolynomial (x : ℕ → K) (log rate occupied : ℕ)
    (firstWeight : Fin 16 → K) (position : ℕ) (pad : PadWords K) (lane : Fin 16) :
    secondPadRow x log rate occupied firstWeight position pad lane =
      (lanePolynomial x log (fun b =>
        foldedPadWord occupied firstWeight (16 * b + lane.val) pad)).eval
        (rowOffset x (log + rate) position) := by
  simp only [secondPadRow, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, lanePolynomial, eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem secondPadRowEval (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (nonzero : ∀ i < log, normalizer x i ≠ 0)
    (firstWeight : Fin 16 → K) (position : ℕ) (valid : position < 2 ^ (log + rate))
    (pad : PadWords K) (lane : Fin 16) :
    secondPadRow x log rate occupied firstWeight position pad lane =
      interleavedRow x log rate (fun w => foldedPadWord occupied firstWeight w pad) position lane :=
    by
  rw [interleavedRowEval x binary log rate nonzero _ position valid lane, secondPadRowPolynomial]
  simp only [Nat.mul_comm _ 16]

/-- Every coefficient of the final fold is retained. The suffix is already
zero for a fitting layout, so adjoining it adds no observations. -/
noncomputable def finalPadWords (log occupied : ℕ) (firstWeight finalWeight : Fin 16 → K) :
    PadWords K →ₗ[K] (Fin (2 ^ log) → K) :=
  LinearMap.pi fun b =>
    (foldLinear finalWeight).comp (LinearMap.pi fun lane =>
      foldedPadWord occupied firstWeight (16 * b.val + lane.val))

/-- The observations already accounted for before adjoining the remaining
clear fields are the opened second-tree rows and the final folded message. -/
noncomputable def retainedPadView (x : ℕ → K) (log rate occupied : ℕ) (queries : Finset ℕ)
    (firstWeight finalWeight : Fin 16 → K) :
    PadWords K →ₗ[K] ((↥queries → Fin 16 → K) × (Fin (2 ^ log) → K)) :=
  (LinearMap.pi fun q : ↥queries => secondPadRow x log rate occupied firstWeight q.val).prod
    (finalPadWords log occupied firstWeight finalWeight)

private theorem finalPadRowEval (x : ℕ → K) (log rate occupied : ℕ)
    (firstWeight finalWeight : Fin 16 → K) (position : ℕ) (pad : PadWords K)
    (fixed : finalPadWords log occupied firstWeight finalWeight pad = 0) :
    foldLinear finalWeight (secondPadRow x log rate occupied firstWeight position pad) = 0 := by
  simp only [foldLinear, secondPadRow, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b hb
  have known := congrFun fixed (⟨b, Finset.mem_range.mp hb⟩ : Fin (2 ^ log))
  change (∑ i, finalWeight i *
    foldedPadWord occupied firstWeight (16 * b + i.val) pad) = 0 at known
  calc
    _ = (novel x log b).eval (rowOffset x (log + rate) position) *
        ∑ i, finalWeight i * foldedPadWord occupied firstWeight (16 * b + i.val) pad := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [known, mul_zero]

/-- In the physical pad model, after fixing the final fold and opened
second-tree rows, the unopened-row image is exactly the kernel of the
final fold. The first-fold pivot follows from its four nonzero challenges. -/
theorem retainedPadLeafRange (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (independent : ∀ i < log + rate, ¬ binarySpan x i (x i))
    (wide : 7 ≤ log) (fit : 88 ≤ occupied)
    (queries : Finset ℕ) (room : queries.card < 88)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (log + rate))
    (closed : ℕ) (valid : closed < 2 ^ (log + rate)) (unopened : closed ∉ queries)
    (first final : ℕ → K) (nonzero : ∀ i < 4, first i ≠ 0) :
    LinearMap.range
      ((secondPadRow x log rate occupied (weights16 first) closed).domRestrict
        (LinearMap.ker (retainedPadView x log rate occupied queries
          (weights16 first) (weights16 final)))) =
      LinearMap.ker (foldLinear (weights16 final)) := by
  apply le_antisymm
  · rintro _ ⟨pad, rfl⟩
    have fixes := LinearMap.mem_ker.mp pad.property
    have fixed : finalPadWords log occupied (weights16 first) (weights16 final) pad.val = 0 :=
      congrArg Prod.snd fixes
    exact LinearMap.mem_ker.mpr (finalPadRowEval x log rate occupied _ _ closed pad.val fixed)
  · intro direction h
    obtain ⟨target, openZero, closedValue, finalZero, _⟩ :=
      closedRowEncoderLift x binary log rate independent wide queries room inDomain closed valid
        unopened (weights16 first) (weights16 final) direction (weights16Sum first)
        (weights16Pivot first nonzero) (LinearMap.mem_ker.mp h)
    let pad := prefixPads (weights16 first) target
    have lifted (block : ℕ) (lane : Fin 16) :
        foldedPadWord occupied (weights16 first) (16 * block + lane.val) pad =
          padLift (weights16 first) target block lane.val :=
      foldedPadLift occupied fit _ _ block lane
    have message (w : ℕ) :
        foldedPadWord occupied (weights16 first) w pad =
          padLift (weights16 first) target (w / 16) (w % 16) := by
      simpa only [Nat.div_add_mod] using lifted (w / 16) ⟨w % 16, by omega⟩
    have rowAt (q : ℕ) (hq : q < 2 ^ (log + rate)) (i : Fin 16) :
        secondPadRow x log rate occupied (weights16 first) q pad i =
          interleavedRow x log rate
            (fun w => padLift (weights16 first) target (w / 16) (w % 16)) q i := by
      rw [secondPadRowEval x binary log rate occupied
        (fun i hi => normalizerNonzero x binary i (independent i (by omega))) _ q hq]
      simp only [message]
    refine ⟨⟨pad, LinearMap.mem_ker.mpr (Prod.ext ?_ ?_)⟩, ?_⟩
    · funext q i
      change secondPadRow x log rate occupied (weights16 first) q.val pad i = 0
      rw [rowAt q.val (inDomain q.val q.property)]
      exact openZero q.val q.property i
    · funext b
      change (∑ i, weights16 final i *
        foldedPadWord occupied (weights16 first) (16 * b.val + i.val) pad) = 0
      simpa only [message, Nat.mul_comm b.val 16] using finalZero b.val b.isLt
    · funext i
      change secondPadRow x log rate occupied (weights16 first) closed pad i = direction i
      rw [rowAt closed valid]
      exact closedValue i

/-- With the final folded message fixed, the variations at up to 88
second-tree rows can be prescribed jointly in the final-fold kernel. -/
theorem openedPadRowsAtFixedFinal (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (independent : ∀ i < log + rate, ¬ binarySpan x i (x i))
    (wide : 7 ≤ log) (fit : 88 ≤ occupied) (first final : ℕ → K)
    (nonzero : ∀ i < 4, first i ≠ 0) (queries : Finset ℕ) (room : queries.card ≤ 88)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (log + rate))
    (target : ℕ → Fin 16 → K)
    (compatible : ∀ q ∈ queries, foldLinear (weights16 final) (target q) = 0) :
    ∃ pad : PadWords K, finalPadWords log occupied (weights16 first) (weights16 final) pad = 0 ∧
      ∀ q ∈ queries, secondPadRow x log rate occupied (weights16 first) q pad = target q := by
  induction queries using Finset.induction_on with
  | empty => exact ⟨0, map_zero _, by simp⟩
  | insert q previous fresh ih =>
    have smaller : previous.card < 88 := by
      rw [Finset.card_insert_of_notMem fresh] at room
      omega
    have previousDomain (p : ℕ) (hp : p ∈ previous) : p < 2 ^ (log + rate) :=
      inDomain p (Finset.mem_insert_of_mem hp)
    obtain ⟨pad, finalZero, previousRows⟩ := ih smaller.le previousDomain
      (fun p hp => compatible p (Finset.mem_insert_of_mem hp))
    let changeRow := target q - secondPadRow x log rate occupied (weights16 first) q pad
    have changeFits : changeRow ∈ LinearMap.ker (foldLinear (weights16 final)) := by
      rw [LinearMap.mem_ker, show changeRow = target q - _ from rfl, map_sub,
        compatible q (Finset.mem_insert_self q previous),
        finalPadRowEval x log rate occupied _ _ q pad finalZero, sub_zero]
    rw [← retainedPadLeafRange x binary log rate occupied independent wide fit previous smaller
      previousDomain q (inDomain q (Finset.mem_insert_self q previous)) fresh first final nonzero]
      at changeFits
    obtain ⟨⟨correction, fixed⟩, realizes⟩ := changeFits
    have retainedZero := LinearMap.mem_ker.mp fixed
    have correctionFinal : finalPadWords log occupied (weights16 first) (weights16 final)
        correction = 0 := congrArg Prod.snd retainedZero
    have earlierZero (p : ℕ) (hp : p ∈ previous) :
        secondPadRow x log rate occupied (weights16 first) p correction = 0 :=
      congrFun (congrArg Prod.fst retainedZero) (⟨p, hp⟩ : ↥previous)
    change secondPadRow x log rate occupied (weights16 first) q correction = changeRow at realizes
    refine ⟨pad + correction, by rw [map_add, finalZero, correctionFinal, add_zero], ?_⟩
    intro p hp
    rw [map_add]
    rcases Finset.mem_insert.mp hp with same | earlier
    · subst p
      rw [realizes]
      dsimp only [changeRow]
      abel
    · rw [earlierZero p earlier, add_zero, previousRows p earlier]

private noncomputable def coefficientColumn (firstWeight finalWeight : Fin 16 → K)
    (coeff : Fin 88 → K) : LinearMap.ker (foldLinear finalWeight) →ₗ[K] PadWords K :=
  (prefixPadsMap firstWeight).comp (LinearMap.pi fun block => LinearMap.pi fun lane =>
    if hb : block < 88 then
      if hi : lane < 16 then coeff ⟨block, hb⟩ •
        (LinearMap.proj ⟨lane, hi⟩).comp (LinearMap.ker (foldLinear finalWeight)).subtype else 0
    else 0)

private theorem coefficientColumnFold (occupied : ℕ) (fit : 88 ≤ occupied)
    (firstWeight finalWeight : Fin 16 → K) (sumOne : ∑ j, firstWeight j = 1)
    (pivot : firstWeight 15 ≠ 0) (coeff : Fin 88 → K)
    (direction : LinearMap.ker (foldLinear finalWeight)) (block : ℕ) (lane : Fin 16) :
    foldedPadWord occupied firstWeight (16 * block + lane.val)
      (coefficientColumn firstWeight finalWeight coeff direction) =
      if h : block < 88 then coeff ⟨block, h⟩ * direction.val lane else 0 := by
  rw [coefficientColumn, LinearMap.comp_apply, prefixPadsMapApply, foldedPadLift occupied fit,
    padLiftPrefix firstWeight sumOne pivot _ block lane.val lane.isLt]
  by_cases h : block < 88 <;>
    simp [h, lane.isLt]

private theorem coefficientColumnLeaf (x : ℕ → K) (log rate occupied : ℕ)
    (wide : 7 ≤ log) (fit : 88 ≤ occupied)
    (firstWeight finalWeight : Fin 16 → K) (sumOne : ∑ j, firstWeight j = 1)
    (pivot : firstWeight 15 ≠ 0) (coeff : Fin 88 → K) (p : Polynomial K)
    (basis : (∑ j : Fin 88, C (coeff j) * novel x 7 j.val) = p)
    (direction : LinearMap.ker (foldLinear finalWeight)) (position : ℕ) :
    secondPadRow x log rate occupied firstWeight position
      (coefficientColumn firstWeight finalWeight coeff direction) =
      p.eval (rowOffset x (log + rate) position) • direction.val := by
  funext lane
  rw [secondPadRowPolynomial]
  let target := fun b i =>
    if hb : b < 88 then if hi : i < 16 then coeff ⟨b, hb⟩ * direction.val ⟨i, hi⟩ else 0
    else 0
  have gives (b : ℕ) :
      foldedPadWord occupied firstWeight (16 * b + lane.val)
        (coefficientColumn firstWeight finalWeight coeff direction) =
        padLift firstWeight target b lane.val := by
    rw [coefficientColumnFold occupied fit firstWeight finalWeight sumOne pivot,
      padLiftPrefix firstWeight sumOne pivot _ b lane.val lane.isLt]
    split_ifs with h
    · simp [target, h, lane.isLt]
    · rfl
  simp only [gives, padLiftLanePolynomial x log wide firstWeight sumOne pivot]
  have expanded :
      (∑ b : Fin 88, C (padLift firstWeight target b.val lane.val) * novel x 7 b.val) =
        C (direction.val lane) * p := by
    rw [← basis, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [padLiftPrefix firstWeight sumOne pivot _ b.val lane.val lane.isLt, if_pos b.isLt]
    simp only [target, dif_pos b.isLt, dif_pos lane.isLt, map_mul, mul_assoc]
    rw [mul_left_comm]
  rw [expanded, eval_mul, eval_C]
  exact mul_comm _ _

private theorem coefficientColumnFinal (log occupied : ℕ) (fit : 88 ≤ occupied)
    (firstWeight finalWeight : Fin 16 → K) (sumOne : ∑ j, firstWeight j = 1)
    (pivot : firstWeight 15 ≠ 0) (coeff : Fin 88 → K)
    (direction : LinearMap.ker (foldLinear finalWeight)) :
    finalPadWords log occupied firstWeight finalWeight
      (coefficientColumn firstWeight finalWeight coeff direction) = 0 := by
  funext b
  change (∑ i, finalWeight i * foldedPadWord occupied firstWeight (16 * b.val + i.val)
    (coefficientColumn firstWeight finalWeight coeff direction)) = 0
  simp only [coefficientColumnFold occupied fit firstWeight finalWeight sumOne pivot]
  split_ifs with h
  · have zero : ∑ i, finalWeight i * direction.val i = 0 :=
      LinearMap.mem_ker.mp direction.property
    calc
      _ = coeff ⟨b.val, h⟩ * ∑ i, finalWeight i * direction.val i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [zero, mul_zero]
  · simp

private theorem polynomialPadColumns {ι : Type*} [Fintype ι] (x : ℕ → K)
    (log rate occupied : ℕ) (wide : 7 ≤ log) (fit : 88 ≤ occupied)
    (firstWeight finalWeight : Fin 16 → K) (sumOne : ∑ j, firstWeight j = 1)
    (pivot : firstWeight 15 ≠ 0) (p : ι → Polynomial K)
    (basis : ∀ j, p j ∈ Submodule.span K (novel x 7 '' Set.Iio 88)) :
    ∃ columns : (ι → LinearMap.ker (foldLinear finalWeight)) →ₗ[K] PadWords K,
      (∀ c position, secondPadRow x log rate occupied firstWeight position (columns c) =
        ∑ j, (p j).eval (rowOffset x (log + rate) position) • (c j).val) ∧
      ∀ c, finalPadWords log occupied firstWeight finalWeight (columns c) = 0 := by
  classical
  choose coefficients represents using fun j => prefixCoefficients x (p j) (basis j)
  let columns : (ι → LinearMap.ker (foldLinear finalWeight)) →ₗ[K] PadWords K :=
    ∑ j, (coefficientColumn firstWeight finalWeight (coefficients j)).comp (LinearMap.proj j)
  refine ⟨columns, ?_, ?_⟩
  · intro c position
    simp only [columns, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      coefficientColumnLeaf x log rate occupied wide fit firstWeight finalWeight sumOne pivot
        (coefficients j) (p j) (represents j) (c j) position
  · intro c
    simp only [columns, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      coefficientColumnFinal log occupied fit firstWeight finalWeight sumOne pivot,
      Finset.sum_const_zero]

/-- The two indexed families of columns for the same retained view. The
column formula holds at every position, so a single stack can certify all
closed rows without rebuilding the pad directions for each row. -/
theorem physicalPairedColumns [DecidableEq K] (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (independent : ∀ i < log + rate, ¬ binarySpan x i (x i))
    (wide : 7 ≤ log) (fit : 88 ≤ occupied) (queries : Finset ℕ) (budget : queries.card ≤ 28)
    (first final : ℕ → K) (nonzero : ∀ i < 4, first i ≠ 0) :
    let point := rowOffset x (log + rate)
    let rows := retainedPadView x log rate occupied queries (weights16 first) (weights16 final)
    let leaf := secondPadRow x log rate occupied (weights16 first)
    let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
    ∃ lo hi : (Fin 59 → LinearMap.ker (foldLinear (weights16 final))) →ₗ[K] PadWords K,
      (∀ c, rows (lo c) = 0 ∧ rows (hi c) = 0) ∧
      (∀ c q, leaf q (lo c) = ∑ j, (p j).eval (point q) • (c j).val) ∧
      ∀ c q, leaf q (hi c) = point q • leaf q (lo c) := by
  classical
  let point := rowOffset x (log + rate)
  let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
  let liftCols := polynomialPadColumns (ι := Fin 59) x log rate occupied wide fit
    (weights16 first) (weights16 final) (weights16Sum first) (weights16Pivot first nonzero)
  have prefixIndep (i : ℕ) (hi : i < 7) := independent i (by omega)
  have basis := pairedPrefix x binary prefixIndep (queries.image point)
    (Finset.card_image_le.trans budget)
  obtain ⟨lo, leafLo, finalLo⟩ := liftCols p (fun j => (basis j).1)
  obtain ⟨hi, leafHi, finalHi⟩ := liftCols (fun j => X * p j) (fun j => (basis j).2.1)
  have vanish (q : ↥queries) (j : Fin 59) :
      (p j).eval (point q.val) = 0 ∧ (X * p j).eval (point q.val) = 0 :=
    (basis j).2.2.1 _ (Finset.mem_image_of_mem point q.property)
  refine ⟨lo, hi, ?_, leafLo, ?_⟩
  · intro c
    constructor
    · refine Prod.ext ?_ (finalLo c)
      funext q
      change secondPadRow x log rate occupied (weights16 first) q.val (lo c) = 0
      rw [leafLo]
      exact Finset.sum_eq_zero fun j _ => by rw [(vanish q j).1, zero_smul]
    · refine Prod.ext ?_ (finalHi c)
      funext q
      change secondPadRow x log rate occupied (weights16 first) q.val (hi c) = 0
      rw [leafHi]
      exact Finset.sum_eq_zero fun j _ => by rw [(vanish q j).2, zero_smul]
  · intro c q
    change secondPadRow x log rate occupied (weights16 first) q (hi c) =
      point q • secondPadRow x log rate occupied (weights16 first) q (lo c)
    rw [leafHi, leafLo, Finset.smul_sum]
    simp only [eval_mul, eval_X, mul_smul, point]

/-- Reserve directions can be included on the shifted side of the paired
stack. They leave the complete second-stage message fixed. -/
theorem reservedPadSilent (x : ℕ → K) (log rate occupied : ℕ) (queries : Finset ℕ)
    (firstWeight finalWeight : Fin 16 → K) (pivot : firstWeight 15 ≠ 0)
    (direction : Fin 80 → Fin 15 → K) :
    retainedPadView x log rate occupied queries firstWeight finalWeight
        (reservedPadMap firstWeight direction) = 0 ∧
      ∀ q, secondPadRow x log rate occupied firstWeight q
        (reservedPadMap firstWeight direction) = 0 := by
  have leaf q : secondPadRow x log rate occupied firstWeight q
      (reservedPadMap firstWeight direction) = 0 := by
    funext lane
    simp only [secondPadRow, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, reservedPadFold occupied firstWeight pivot, mul_zero, Finset.sum_const_zero,
      Pi.zero_apply]
  refine ⟨Prod.ext ?_ ?_, leaf⟩
  · funext q
    exact leaf q.val
  · funext b
    change (∑ i, finalWeight i *
      foldedPadWord occupied firstWeight (16 * b.val + i.val)
        (reservedPadMap firstWeight direction)) = 0
    simp [reservedPadFold occupied firstWeight pivot]

/-- At a fixed tape the same two maps give a sufficient rank check for
every unopened second-tree row in the wide fixed layout. The remaining
clear fields are supplied as a linear map on the original pad words. -/
theorem physicalPairedCertificate [DecidableEq K] (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (independent : ∀ i < log + rate, ¬ binarySpan x i (x i))
    (wide : 7 ≤ log) (fit : 88 ≤ occupied)
    (queries : Finset ℕ) (queryBudget : queries.card ≤ 28)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (log + rate))
    (first final : ℕ → K) (nonzero : ∀ i < 4, first i ≠ 0)
    {U : Type*} [AddCommGroup U] [Module K U] (other : PadWords K →ₗ[K] U) :
    let rows := retainedPadView x log rate occupied queries (weights16 first) (weights16 final)
    let leaf := secondPadRow x log rate occupied (weights16 first)
    let point := rowOffset x (log + rate)
    let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
    ∃ lo hi : (Fin 59 → ker (foldLinear (weights16 final))) →ₗ[K] PadWords K,
      (∀ c q, leaf q (lo c) = ∑ j, (p j).eval (point q) • (c j).val) ∧
      (∀ c q, leaf q (hi c) = point q • leaf q (lo c)) ∧
      (finrank K (residual rows other) + finrank K (range (other.comp lo)) ≤
        finrank K (range ((other.comp lo).prod (other.comp hi))) + 13 →
        ∀ closed < 2 ^ (log + rate), closed ∉ queries →
          2 ≤ finrank K (residual (rows.prod other) (leaf closed))) := by
  obtain ⟨lo, hi, silent, valueLo, shift⟩ :=
    physicalPairedColumns x binary log rate occupied independent wide fit queries queryBudget
      first final nonzero
  refine ⟨lo, hi, valueLo, shift, ?_⟩
  intro budget closed valid unopened
  have room : queries.card < 88 := by omega
  have base := retainedPadLeafRange x binary log rate occupied independent wide fit queries room
    inDomain closed valid unopened first final nonzero
  have rank := foldKernelRank (weights16 final) (weights16Sum final)
  apply pairedCertificate _ _ _ (rowOffset x (log + rate) closed) lo hi silent
    (fun c => shift c closed)
  · rw [residual, base, rank]
  · exact budget

/-- The paired rank accounting with the reserved directions included on
the shifted side. A rank bound on the remaining scalar field projection
can be used with this same construction for every unopened row. -/
theorem physicalAugmentedCertificate [DecidableEq K] (x : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (log rate occupied : ℕ) (independent : ∀ i < log + rate, ¬ binarySpan x i (x i))
    (wide : 7 ≤ log) (fit : 88 ≤ occupied)
    (queries : Finset ℕ) (queryBudget : queries.card ≤ 28)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (log + rate))
    (first final : ℕ → K) (nonzero : ∀ i < 4, first i ≠ 0)
    {U : Type*} [AddCommGroup U] [Module K U] (other : PadWords K →ₗ[K] U) :
    let rows := retainedPadView x log rate occupied queries (weights16 first) (weights16 final)
    let leaf := secondPadRow x log rate occupied (weights16 first)
    let point := rowOffset x (log + rate)
    let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
    let C := (Fin 59 → ker (foldLinear (weights16 final))) × (Fin 80 → Fin 15 → K)
    ∃ lo hi : C →ₗ[K] PadWords K,
      (∀ c q, leaf q (lo c) = ∑ j, (p j).eval (point q) • (c.1 j).val) ∧
      (∀ c, rows (lo c) = 0 ∧ rows (hi c) = 0) ∧
      ∀ closed < 2 ^ (log + rate), closed ∉ queries →
        15 + finrank K (range ((other.comp lo).prod (other.comp hi))) ≤
          finrank K (residual (rows.prod other) (leaf closed)) +
            finrank K (residual rows other) + finrank K (range (other.comp lo)) := by
  obtain ⟨lo, hi, silent, valueLo, shift⟩ :=
    physicalPairedColumns x binary log rate occupied independent wide fit queries queryBudget
      first final nonzero
  let C := Fin 59 → ker (foldLinear (weights16 final))
  let D := Fin 80 → Fin 15 → K
  let rows := retainedPadView x log rate occupied queries (weights16 first) (weights16 final)
  let leaf := secondPadRow x log rate occupied (weights16 first)
  let point := rowOffset x (log + rate)
  let lo' := lo.comp (LinearMap.fst K C D)
  let hi' := hi.comp (LinearMap.fst K C D) +
    (reservedPadMap (weights16 first)).comp (LinearMap.snd K C D)
  have reserve (d : D) : rows (reservedPadMap (weights16 first) d) = 0 ∧
      ∀ q, leaf q (reservedPadMap (weights16 first) d) = 0 :=
    reservedPadSilent x log rate occupied queries _ _ (weights16Pivot first nonzero) d
  have quiet (c : C × D) : rows (lo' c) = 0 ∧ rows (hi' c) = 0 := by
    refine ⟨(silent c.1).1, ?_⟩
    change rows (hi c.1 + reservedPadMap (weights16 first) c.2) = 0
    rw [map_add, (silent c.1).2, (reserve c.2).1, add_zero]
  have shifted (q : ℕ) (c : C × D) : leaf q (hi' c) = point q • leaf q (lo' c) := by
    change leaf q (hi c.1 + reservedPadMap (weights16 first) c.2) = point q • leaf q (lo c.1)
    rw [map_add, (reserve c.2).2 q, add_zero]
    exact shift c.1 q
  refine ⟨lo', hi', fun c q => valueLo c.1 q, quiet, ?_⟩
  intro closed valid unopened
  have room : queries.card < 88 := by omega
  have base : residual rows (leaf closed) = ker (foldLinear (weights16 final)) :=
    retainedPadLeafRange x binary log rate occupied independent wide fit queries room inDomain
      closed valid unopened first final nonzero
  have rank := foldKernelRank (weights16 final) (weights16Sum final)
  have accounting := pairedRankAccounting rows other (leaf closed) (point closed) lo' hi' quiet
    (shifted closed)
  rw [base, rank] at accounting
  exact accounting

#print axioms bindLowDot
#print axioms bindLowFour
#print axioms weights16Sum
#print axioms weights16Pivot
#print axioms rawPadEquiv
#print axioms reservedPadFold
#print axioms reservedPadSilent
#print axioms maskedDataPadMatchesHome
#print axioms foldedPadBind
#print axioms foldedPadLift
#print axioms secondPadRowEval
#print axioms openedPadRowsAtFixedFinal
#print axioms retainedPadLeafRange
#print axioms physicalPairedColumns
#print axioms physicalPairedCertificate
#print axioms physicalAugmentedCertificate

end Hinoki.SecondTreeHiding
