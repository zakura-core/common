import Isa.Sym.SlicesSound
import Isa.Sym.OpLemmas
/-! # Soundness of the simplification of operations on data -/
namespace Isa.Sym

variable {σ : Nat → W}

attribute [-simp] BitVec.getLsbD_eq_getElem

theorem catEval_single_c (v : W) (lo len : Nat) :
    catEval σ [⟨.c v, lo, len⟩] = BitVec.ofNat 64 ((v.toNat >>> lo) % 2 ^ len) := by
  simp [catEval, catNat, Atom.eval]

theorem isWhole_sound {s : Slice} (h : isWhole s = true) : catEval σ [s] = s.src.eval σ := by
  obtain ⟨a, lo, len⟩ := s
  simp only [isWhole, kif_eq, beq_eq, Bool.cond_eq_ite, decide_eq_true_eq] at h
  split at h
  · simp only [decide_eq_true_eq] at h
    subst lo len
    exact catEval_whole a
  · cases h

theorem ofNorm_sound (cx : Ctx) (l : List Slice) : (ofNorm l).Is cx (catEval cx.σ l) := by
  unfold ofNorm
  split
  · rfl
  · rename_i s
    unfold ofOne
    split <;> rename_i a ha <;> cases e : isWhole s
    · obtain ⟨_, _, _⟩ := s; cases ha; exact catEval_single_c ..
    · exact (isWhole_sound e).trans (by rw [ha]; rfl)
    · rfl
    · exact (isWhole_sound e).trans (by rw [ha]; rfl)
  · rfl

theorem ofNorm_c {l : List Slice} {v} (h : ofNorm l = .c v) : v = catEval σ l := by
  have := ofNorm_sound ⟨⟨fun _ => none, fun _ => 0⟩, fun _ => 0, σ, fun _ => 0⟩ l
  rw [h] at this
  exact this.symm

theorem ofNorm_n {l : List Slice} {i} (h : ofNorm l = .n i) : σ i = catEval σ l := by
  have := ofNorm_sound ⟨⟨fun _ => none, fun _ => 0⟩, fun _ => 0, σ, fun _ => 0⟩ l
  rw [h] at this
  exact this.symm

theorem const?_sound {l : List Slice} {v : W} (h : const? l = some v) : catEval σ l = v := by
  unfold const? at h
  split at h
  · cases h; exact (ofNorm_c ‹_›).symm
  · cases h

theorem isZero_sound {l : List Slice} (h : isZero l = true) : catEval σ l = 0 := by
  unfold isZero at h
  split at h
  · rename_i v hv
    rw [const?_sound hv]
    exact BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
  · cases h

theorem ofSlices_sound (cx : Ctx) (l : List Slice) : (ofSlices l).Is cx (catEval cx.σ l) := by
  have := ofNorm_sound cx (norm l)
  rwa [catEval_norm] at this

theorem mod_of_bits {a b : W} {w : Nat} (h : ∀ i, i < w → a.getLsbD i = b.getLsbD i) : a.toNat % 2 ^ w = b.toNat % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
  by_cases hi : i < w <;> simp [hi, h]

theorem lowGen_bit (l : List Slice) (w i : Nat) (hi : i < w) :
    (catEval σ (lowGen l w)).getLsbD i = (catEval σ l).getLsbD i := by
  have key : bit σ (norm (fit l w)) i = bit σ l i := by simp [bit_norm, bit_fit, hi]
  unfold lowGen
  split
  · rename_i j lo k e
    rw [e] at key
    simp only [kif_eq, beq_eq]
    by_cases h0 : lo = 0 <;> by_cases hk : k = w <;> try (simp [h0, hk, catEval_bit, ← key]; done)
    subst hk h0
    simp only [decide_true, Bool.cond_true, catEval_bit, ← key, whole, bit, hi]
    by_cases h : i < 64 <;> simp [h]
  · simp [catEval_bit, key, ← bit_norm (fit l w)]

theorem low_sound (l : List Slice) (w : Nat) : (catEval σ (low l w)).toNat % 2 ^ w = (catEval σ l).toNat % 2 ^ w := by
  apply mod_of_bits
  intro i hi
  unfold low
  cases Nat.beq w 64
  case true => rfl
  dsimp only
  split
  · rename_i j lo k
    simp only [kif_eq, beq_eq, ble_eq]
    by_cases h0 : lo = 0
    · by_cases hk : w ≤ k
      · subst h0
        simp only [hk, decide_true, Bool.cond_true, catEval_bit, whole, bit, show i < k by omega]
        by_cases h : i < 64 <;> simp [h]
      · simp [h0, hk]
    · simp only [h0, decide_false, Bool.cond_false]
      exact lowGen_bit _ _ _ hi
  · exact lowGen_bit _ _ _ hi

theorem hasOne_bit : ∀ l : List Slice, hasOne l = true → ∃ i, i < total l ∧ bit σ l i = true
  | [], h => by cases h
  | s :: r, h => by
    simp only [hasOne, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i v hv
        have h0 : s.nat v ≠ 0 := by simpa [beq_eq] using h
        obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
        rw [nat_testBit] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        exact ⟨i, by simp only [total]; omega, by simp [bit, hi, hv, Atom.eval]⟩
      · cases h
    · obtain ⟨i, h1, h2⟩ := hasOne_bit r h
      exact ⟨s.len + i, by simp only [total]; omega, by simp [bit, h2, show ¬ s.len + i < s.len by omega]⟩

theorem hasOne_sound {l : List Slice} (h : hasOne (fit l 64) = true) : catEval σ l ≠ 0 := by
  obtain ⟨i, h1, h2⟩ := hasOne_bit (σ := σ) _ h
  rw [total_fit] at h1
  intro e
  have := catEval_bit (σ := σ) l i
  simp [e, h1] at this
  simp [bit_fit, this] at h2

theorem bit_extS (x : List Slice) (lo len i : Nat) (hi : i < 64) :
    bit σ (extS x lo len) i = (decide (i < len) && (catEval σ x).getLsbD (lo + i)) := by
  simp only [extS, bit_fit, bit_skip, catEval_bit, kif_eq, ble_eq, Nat.sub_eq, ← Bool.and_assoc]
  congr 1
  by_cases h : len ≤ 64 - lo <;> by_cases h1 : i < len <;> by_cases h2 : lo + i < 64 <;> simp [h, h1, h2] <;> omega

theorem ext_bit (a : W) (lo len i : Nat) (hi : i < 64) :
    (a.ext lo len).getLsbD i = (decide (i < len) && a.getLsbD (lo + i)) := by
  simp [W.ext, BitVec.getLsbD_ofNat, hi, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]

theorem shlS_sound (x : List Slice) (k : Nat) : catEval σ (shlS x k) = catEval σ x <<< k := by
  apply catEval_ext
  intro i hi
  simp only [shlS, Nat.sub_eq, bit_zeros, bit_fit, BitVec.getLsbD_shiftLeft, catEval_bit]
  by_cases h : i < k
  · simp [h, show ¬ k ≤ i by omega]
  · simp [h, hi, show k ≤ i by omega, show i - k < 64 - k by omega, show i - k < 64 by omega]

theorem top_zero {x : List Slice} {j : Nat} (h : isZero (norm (extS x j 1)) = true) : (catEval σ x).getLsbD j = false := by
  have h1 := isZero_sound (σ := σ) h
  have h2 := catEval_bit (σ := σ) (norm (extS x j 1)) 0
  rw [h1, bit_norm, bit_extS _ _ _ _ (by omega)] at h2
  simpa using h2.symm

def Simp.ev (σ : Nat → W) : Simp → W
  | .val l => catEval σ l
  | .op o x y z => o.eval (catEval σ x) (catEval σ y) (catEval σ z)

theorem tryTern_sound {full imm x y z o z'} {w : W} (h0 : w = o.eval (catEval σ x) (catEval σ y) (catEval σ z'))
    (h : ∀ i, i < 64 → w.getLsbD i =
      ternAt imm ((catEval σ x).getLsbD i) ((catEval σ y).getLsbD i) ((catEval σ z).getLsbD i)) :
    (tryTern full imm x y z o z').ev σ = w := by
  unfold tryTern
  split
  · rename_i l hl
    exact catEval_ext fun i hi => by rw [ternSlices_bit hl i hi, h i hi]
  · exact h0.symm

theorem beside_bit {x y l : List Slice} (h : beside x y = some l) (i : Nat) :
    bit σ l i = (bit σ x i || bit σ y i) ∧ (bit σ x i && bit σ y i) = false := by
  unfold beside at h
  split at h
  · cases h; exact above_bit ‹_› i
  · rw [Bool.or_comm, Bool.and_comm]; exact above_bit h i

theorem beside_or {x y l : List Slice} (h : beside x y = some l) : catEval σ l = catEval σ x ||| catEval σ y :=
  catEval_ext fun i hi => by simp [(beside_bit h i).1, catEval_bit, hi]

theorem beside_add {x y l : List Slice} (h : beside x y = some l) : catEval σ l = catEval σ x + catEval σ y := by
  rw [beside_or h, BitVec.add_eq_or_of_and_eq_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa [catEval_bit, hi] using (beside_bit (σ := σ) h i).2

theorem simpAdd_sound (x y : List Slice) : (simpAdd x y).ev σ = catEval σ x + catEval σ y := by
  unfold simpAdd
  cases e1 : isZero y
  case true => simp [Simp.ev, isZero_sound e1]
  cases e2 : isZero x
  case true => simp [Simp.ev, isZero_sound e2]
  simp only [Bool.cond_false]
  split
  · exact beside_add ‹_›
  · rfl

theorem simpSub_sound (x y : List Slice) : (simpSub x y).ev σ = catEval σ x - catEval σ y := by
  unfold simpSub
  cases e : isZero y
  · cases e2 : sameSlices x y
    · rfl
    · cases eq_of_sameSlices e2; simp [Simp.ev]
  · simp [Simp.ev, isZero_sound e]

theorem mask_const {y : List Slice} {r} (h : (const? y).bind mask? = some r) : mask? (catEval σ y) = some r := by
  obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  rwa [const?_sound h1]

theorem zero_or {x y : List Slice} (h : (isZero x || isZero y) = true) : catEval σ x = 0 ∨ catEval σ y = 0 := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact Or.inl (isZero_sound h)
  · exact Or.inr (isZero_sound h)

theorem sval_zero (w : Nat) : W.sval 0#64 w = 0 := by
  simp [W.sval, Nat.two_pow_pos]

theorem simp_sound (o : Op) (x y z : List Slice) :
    (simp o x y z).ev σ = o.eval (catEval σ x) (catEval σ y) (catEval σ z) := by
  cases o <;> simp only [simp]
  case add => exact simpAdd_sound x y
  case sub => exact simpSub_sound x y
  case adc =>
    cases e : isZero z
    · rfl
    · simp [simpAdd_sound, Op.eval, isZero_sound e]
  case sbb =>
    cases e : isZero z
    · cases e2 : sameSlices x y
      · rfl
      · cases eq_of_sameSlices e2; simp [Simp.ev, Op.eval]
    · simp [simpSub_sound, Op.eval, isZero_sound e]
  case mul =>
    cases e : isZero x || isZero y
    · simp only [Bool.cond_false]
      split
      · rename_i k h
        rw [Simp.ev, shlS_sound, Op.eval, mul_pow (mask_const h)]
      · rename_i k h _
        rw [Simp.ev, shlS_sound, Op.eval, BitVec.mul_comm, mul_pow (mask_const h)]
      · rfl
    · rcases zero_or (σ := σ) e with h | h <;> simp [Simp.ev, Op.eval, h]
  case umulh | smulh | mul52lo | mul52hi | mul32u | mul32s =>
    cases e : isZero x || isZero y
    · rfl
    · rcases zero_or (σ := σ) e with h | h <;> simp [Simp.ev, Op.eval, h, sval_zero]
  case carry w =>
    cases e : Nat.blt 0 w && ((isZero x && isZero y) || (isZero z && (isZero x || isZero y)))
    · rfl
    · simp only [Bool.and_eq_true, Bool.or_eq_true, blt_eq, decide_eq_true_eq] at e
      have h2 : 2 ≤ 2 ^ w := by
        obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
        have := Nat.two_pow_pos k
        omega
      have hx := Nat.mod_lt (catEval σ x).toNat (Nat.two_pow_pos w)
      have hy := Nat.mod_lt (catEval σ y).toNat (Nat.two_pow_pos w)
      rcases e.2 with ⟨h, h'⟩ | ⟨h, h' | h'⟩ <;>
        simp [Simp.ev, Op.eval, W.ofBool, isZero_sound h, isZero_sound h'] <;> omega
  case borrow w =>
    cases e : isZero y && isZero z
    · cases e2 : sameSlices x y
      rotate_left
      · cases eq_of_sameSlices e2
        apply catEval_ext
        intro i hi
        simp only [bit_fit, Op.eval, W.ofBool]
        have h0 := catEval_bit (σ := σ) z 0
        rw [← BitVec.testBit_toNat, Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one (catEval σ z).toNat with h | h <;> rw [h] at h0 ⊢ <;>
          by_cases h1 : i = 0 <;> simp [h1] at h0 ⊢ <;> simp [*] <;> omega
      · rfl
    · simp only [Bool.and_eq_true] at e
      simp [Simp.ev, Op.eval, W.ofBool, isZero_sound e.1, isZero_sound e.2]
  case and =>
    refine tryTern_sound rfl fun i _ => ?_
    rw [Op.eval, BitVec.getLsbD_and]
    cases (catEval σ x).getLsbD i <;> cases (catEval σ y).getLsbD i <;> simp [ternAt] <;> decide
  case or =>
    refine tryTern_sound rfl fun i _ => ?_
    rw [Op.eval, BitVec.getLsbD_or]
    cases (catEval σ x).getLsbD i <;> cases (catEval σ y).getLsbD i <;> simp [ternAt] <;> decide
  case xor =>
    refine tryTern_sound rfl fun i _ => ?_
    rw [Op.eval, BitVec.getLsbD_xor]
    cases (catEval σ x).getLsbD i <;> cases (catEval σ y).getLsbD i <;> simp [ternAt] <;> decide
  case tern imm => exact tryTern_sound rfl fun i hi => tern_bit imm _ _ _ i hi
  case shl =>
    split
    · rename_i k h
      simp only [blt_eq, Op.eval, const?_sound h]
      by_cases hk : k.toNat < 64 <;> simp [hk, Simp.ev, shlS_sound]
    · cases e : isZero x
      · rfl
      · simp [Simp.ev, Op.eval, isZero_sound e]
  case shr =>
    split
    · rename_i k h
      apply catEval_ext
      intro i hi
      simp only [bit_extS _ _ _ _ hi, Op.eval, const?_sound h]
      split
      · simp [hi]
      · simp [BitVec.getLsbD_of_ge (catEval σ x) (k.toNat + i) (by omega)]
    · cases e : isZero x
      · rfl
      · simp [Simp.ev, Op.eval, isZero_sound e]
  case sar =>
    cases e : isZero y
    · simp only [Bool.cond_false]
      split
      · rename_i k h
        cases e2 : isZero (norm (extS x 63 1))
        · rfl
        · have ht := top_zero (σ := σ) e2
          apply catEval_ext
          intro i hi
          simp only [bit_extS _ _ _ _ hi, Op.eval, const?_sound h, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
          by_cases h1 : k.toNat + i < 64
          · simp [hi, h1, show min k.toNat 63 = k.toNat by omega, show ¬ 64 ≤ i by omega]
          · rw [BitVec.getLsbD_of_ge (catEval σ x) (k.toNat + i) (by omega)]
            split
            · rw [show min k.toNat 63 + i = 63 by omega]; simp [ht]
            · simp [ht]
      · rfl
    · simp [Simp.ev, Op.eval, isZero_sound e]
  case rol =>
    split
    · rename_i k h
      apply catEval_ext
      intro i hi
      have hk : k.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
      have ht : total (extS x (64 - k.toNat % 64) (k.toNat % 64)) = k.toNat % 64 := by
        rw [extS, total_fit, ble_eq, Nat.sub_eq, decide_eq_true (by omega)]
      simp only [bit_append, ht, bit_extS _ _ _ _ hi, bit_fit, Op.eval, const?_sound h, BitVec.getLsbD_rotateLeft, Nat.mod_mod]
      by_cases h1 : i < k.toNat % 64
      · simp [h1]
      · simp [h1, hi, catEval_bit, show i - k.toNat % 64 < 64 - k.toNat % 64 by omega, show i - k.toNat % 64 < 64 by omega]
    · rfl
  case ext lo len =>
    exact catEval_ext fun i hi => by rw [bit_extS _ _ _ _ hi, Op.eval, ext_bit _ _ _ _ hi]
  case sext w =>
    simp only [beq_eq, blt_eq]
    by_cases hw : w = 64
    · subst hw
      simp only [decide_true, Bool.cond_true, Simp.ev, Op.eval]
      have : W.sval (catEval σ x) 64 = (catEval σ x).toInt := by
        simp [W.sval, BitVec.toInt, Nat.mod_eq_of_lt (catEval σ x).isLt]
      rw [this, BitVec.ofInt_toInt]
    · simp only [hw, decide_false, Bool.cond_false]
      cases e : decide (0 < w) && decide (w < 64) && isZero (norm (extS x (w - 1) 1))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        have ht := top_zero (σ := σ) e.2
        obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
        have h1 : (catEval σ x).toNat % 2 ^ (k + 1) = (catEval σ x).toNat % 2 ^ k := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
          by_cases h : i = k
          · subst h; simpa using ht
          · congr 1; simp; omega
        have h2 := Nat.mod_lt (catEval σ x).toNat (Nat.two_pow_pos k)
        have h3 : W.sval (catEval σ x) (k + 1) = ((catEval σ x).toNat % 2 ^ (k + 1) : Nat) := by
          simp only [W.sval]
          rw [ite_eq_left (by omega)]
        apply catEval_ext
        intro i hi
        simp only [Op.eval, h3, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, bit_fit,
          BitVec.testBit_toNat, catEval_bit]
        simp [hi]
  case eqz =>
    cases e : hasOne (fit x 64)
    · rfl
    · have := hasOne_sound (σ := σ) e
      simp only [Bool.cond_true, Simp.ev, Op.eval, W.ofBool, this]; rfl
  case ltu =>
    cases e : isZero y
    · rfl
    · simp [Simp.ev, Op.eval, W.ofBool, isZero_sound e]
  case mux =>
    cases e2 : sameSlices y z
    rotate_left
    · cases eq_of_sameSlices e2; simp [Simp.ev, Op.eval]
    · cases e : hasOne (fit x 64)
      · rfl
      · have := hasOne_sound (σ := σ) e
        simp only [Bool.cond_true, Simp.ev, Op.eval, this]; rfl
  case pdep =>
    split
    · rename_i lo len h
      have hm := mask?_sound (mask_const (σ := σ) h)
      apply catEval_ext
      intro i hi
      rw [pdep_mask (mask_const h), bit_zeros, bit_fit, catEval_bit]
      by_cases h1 : lo ≤ i <;> by_cases h2 : i < lo + len <;>
        simp [h1, h2, show i - lo < 64 by omega] <;> omega
    · rfl
  case pext =>
    split
    · rename_i lo len h
      exact catEval_ext fun i hi => by rw [pext_mask (mask_const h), bit_extS _ _ _ _ hi]
    · rfl
  all_goals rfl

end Isa.Sym
