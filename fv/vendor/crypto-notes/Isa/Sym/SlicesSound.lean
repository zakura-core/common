import Isa.Sym.Slices
/-! # Soundness of the operations on slices, bit by bit -/
namespace Isa.Sym

/-- Bit `i` of a concatenation. -/
def bit (σ : Nat → W) : List Slice → Nat → Bool
  | [], _ => false
  | s :: r, i => if i < s.len then (s.src.eval σ).getLsbD (s.lo + i) else bit σ r (i - s.len)

def total : List Slice → Nat
  | [] => 0
  | s :: r => s.len + total r

variable {σ : Nat → W}

attribute [-simp] BitVec.getLsbD_eq_getElem

theorem testBit_piece (x lo len i : Nat) : ((x >>> lo) % 2 ^ len).testBit i = (decide (i < len) && x.testBit (lo + i)) := by
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem catNat_testBit : ∀ (l : List Slice) (i : Nat), (catNat σ l).testBit i = bit σ l i
  | [], i => by simp [catNat, bit]
  | s :: r, i => by
    simp only [catNat, bit]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), testBit_piece, catNat_testBit r]
    split <;> simp [*, BitVec.testBit_toNat]

theorem catEval_bit (l : List Slice) (i : Nat) : (catEval σ l).getLsbD i = (decide (i < 64) && bit σ l i) := by
  simp [catEval, BitVec.getLsbD_ofNat, catNat_testBit]

theorem catEval_ext {l : List Slice} {w : W} (h : ∀ i, i < 64 → bit σ l i = w.getLsbD i) : catEval σ l = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [catEval_bit, hi, h i hi]

theorem catEval_congr {l l' : List Slice} (h : ∀ i, i < 64 → bit σ l i = bit σ l' i) : catEval σ l = catEval σ l' :=
  catEval_ext fun i hi => by simp [catEval_bit, hi, h i hi]

@[simp] theorem catEval_nil : catEval σ [] = 0 := rfl

@[simp] theorem catEval_whole (a : Atom) : catEval σ (whole a) = a.eval σ :=
  catEval_ext fun i hi => by simp [whole, bit, hi]

theorem blt_eq (a b : Nat) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · simp [h, Nat.blt_eq]
  · simp only [h, decide_false]; cases e : Nat.blt a b; rfl; exact absurd (Nat.blt_eq ▸ e) h
theorem ble_eq (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.ble_eq]
  · simp only [h, decide_false]; cases e : Nat.ble a b; rfl; exact absurd (Nat.ble_eq ▸ e) h
theorem beq_eq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false]; cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h

theorem bit_zeros (n i : Nat) (r : List Slice) : bit σ (zeros n :: r) i = (decide (n ≤ i) && bit σ r (i - n)) := by
  by_cases h : i < n <;> simp [zeros, bit, Atom.eval, h] <;> omega

theorem bit_fit : ∀ (l : List Slice) (n i : Nat), bit σ (fit l n) i = (decide (i < n) && bit σ l i)
  | [], n, i => by simp [fit_nil, bit_zeros, bit]
  | s :: r, n, i => by
    simp only [fit_cons, ble_eq]
    by_cases h : n ≤ s.len
    · by_cases h2 : i < n
      · have : i < s.len := by omega
        simp [h, bit, h2, this]
      · simp [h, bit, h2]
    · by_cases h3 : i < s.len
      · have : i < n := by omega
        simp [h, bit, h3, this]
      · simp only [h, bit, h3, decide_false, Bool.cond_false, ite_false, bit_fit r]
        congr 1; simp; omega

theorem total_fit : ∀ (l : List Slice) (n : Nat), total (fit l n) = n
  | [], n => by simp [fit_nil, total, zeros]
  | s :: r, n => by
    simp only [fit_cons, ble_eq]
    by_cases h : n ≤ s.len <;> simp [h, total, total_fit r]; omega

theorem bit_skip : ∀ (l : List Slice) (n i : Nat), bit σ (skip l n) i = bit σ l (n + i)
  | [], n, i => by simp [skip_nil, bit]
  | s :: r, n, i => by
    simp only [skip_cons, ble_eq]
    by_cases h : s.len ≤ n
    · have : ¬ n + i < s.len := by omega
      simp only [h, decide_true, Bool.cond_true, bit_skip r, bit, this, ite_false]
      congr 1; omega
    · simp only [h, decide_false, Bool.cond_false, bit]
      by_cases h2 : i < s.len - n
      · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.add_assoc]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]; congr 1; omega

theorem bit_append : ∀ (l r : List Slice) (i : Nat),
    bit σ (l ++ r) i = if i < total l then bit σ l i else bit σ r (i - total l)
  | [], r, i => by simp [total]
  | s :: l, r, i => by
    simp only [List.cons_append, bit, total, bit_append l]
    by_cases h : i < s.len
    · simp [h, show i < s.len + total l by omega]
    · by_cases h2 : i - s.len < total l
      · simp [h, h2, show i < s.len + total l by omega]
      · simp [h, h2, show ¬ i < s.len + total l by omega, Nat.sub_sub]

theorem nat_testBit (s : Slice) (v : W) (i : Nat) : (s.nat v).testBit i = (decide (i < s.len) && v.getLsbD (s.lo + i)) := by
  simp [nat_eq, BitVec.testBit_toNat]

theorem getLsbD_nat (s : Slice) (v : W) (i : Nat) (h : i < s.len) :
    (BitVec.ofNat 64 (s.nat v)).getLsbD i = v.getLsbD (s.lo + i) := by
  rw [BitVec.getLsbD_ofNat, nat_testBit]
  by_cases h2 : i < 64
  · simp [h, h2]
  · simp [h2]; exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem bit_consC (s : Slice) (v : W) (hv : s.src = .c v) (r : List Slice) (i : Nat) :
    bit σ (consC s v r) i = bit σ (s :: r) i := by
  unfold consC
  split
  · simp only [kif_eq, beq_eq]
    by_cases h : s.nat v = 0
    · have := nat_testBit s v i
      simp only [h, decide_true, Bool.cond_true, bit, hv, Atom.eval]
      split
      · simp_all
      · rfl
    · simp only [h, decide_false, Bool.cond_false, bit, hv, Atom.eval]
      split
      · simp [getLsbD_nat, *]
      · rfl
  · rename_i t r'
    split
    · rename_i u hu
      simp only [kif_eq, ble_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
      by_cases h : s.len + t.len ≤ 64
      · simp only [h, decide_true, Bool.cond_true, bit, hv, hu, Atom.eval, Nat.zero_add]
        have hl : s.nat v < 2 ^ s.len := Nat.mod_lt _ (Nat.two_pow_pos _)
        rw [BitVec.getLsbD_ofNat, Nat.add_comm (s.nat v), Nat.testBit_two_pow_mul_add _ hl, nat_testBit, nat_testBit]
        by_cases h1 : i < s.len
        · simp [h1, show i < s.len + t.len by omega, show i < 64 by omega]
        · by_cases h2 : i - s.len < t.len
          · simp [h1, h2, show i < s.len + t.len by omega, show i < 64 by omega]
          · simp [h1, h2, show ¬ i < s.len + t.len by omega, Nat.sub_sub]
      · simp [h]
    · simp only [bit, hv, Atom.eval]
      split
      · simp [getLsbD_nat, *]
      · rfl

theorem bit_consN (s : Slice) (a : Nat) (hv : s.src = .n a) (r : List Slice) (i : Nat) :
    bit σ (consN s a r) i = bit σ (s :: r) i := by
  unfold consN
  split
  · rfl
  · rename_i t r'
    split
    · rfl
    · rename_i j hj
      simp only [kif_eq, beq_eq, Nat.add_eq]
      by_cases h1 : a = j
      · subst h1
        by_cases h2 : s.lo + s.len = t.lo
        · simp only [h2, decide_true, Bool.cond_true, bit, hv, hj]
          by_cases h1 : i < s.len
          · simp [h1, show i < s.len + t.len by omega]
          · by_cases h3 : i - s.len < t.len
            · simp only [h1, h3, show i < s.len + t.len by omega, ite_true, ite_false]; congr 1; omega
            · simp [h1, h3, show ¬ i < s.len + t.len by omega, Nat.sub_sub]
        · simp [h2]
      · simp [h1]

theorem bit_consNorm (s : Slice) (r : List Slice) (i : Nat) : bit σ (consNorm s r) i = bit σ (s :: r) i := by
  unfold consNorm
  simp only [kif_eq, beq_eq]
  by_cases h0 : s.len = 0
  · simp [h0, bit]
  simp only [h0, decide_false, Bool.cond_false]
  split
  · exact bit_consC _ _ ‹_› _ _
  · exact bit_consN _ _ ‹_› _ _

theorem below_bit {t : List Slice} : ∀ {l : List Slice} {n : Nat} {r}, below t l n = some r → ∀ i,
    bit σ r i = (bit σ l i || bit σ (zeros n :: t) i) ∧ (n ≤ i → bit σ l i = false)
  | [], n, r, h, i => by cases h; simp [bit]
  | s :: l, n, r, h, i => by
    simp only [below_cons, ble_eq] at h
    by_cases h1 : s.len ≤ n
    · simp only [h1, decide_true, Bool.cond_true] at h
      obtain ⟨r', h2, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := below_bit h2 (i - s.len)
      rw [bit_zeros] at ih ⊢
      simp only [bit]
      by_cases h3 : i < s.len
      · simp [h3, show ¬ n ≤ i by omega]
      · simp only [h3, ite_false, ih.1]
        refine ⟨?_, fun h => ih.2 (by omega)⟩
        by_cases h4 : n ≤ i
        · simp [h4, show n - s.len ≤ i - s.len by omega, show i - s.len - (n - s.len) = i - n by omega]
        · simp [h4, show ¬ n - s.len ≤ i - s.len by omega]
    · simp [h1] at h

theorem above_bit {x y r : List Slice} (h : above x y = some r) (i : Nat) :
    bit σ r i = (bit σ x i || bit σ y i) ∧ (bit σ x i && bit σ y i) = false := by
  unfold above at h
  split at h
  · cases h
  rename_i s t
  split at h
  case h_2 => cases h
  rename_i v hv
  cases e : Nat.beq v.toNat 0 <;> rw [e] at h
  · cases h
  have hz : v = 0 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true e)
  have e2 : bit σ (s :: t) i = bit σ (zeros s.len :: t) i := by simp [bit, zeros, hv, hz, Atom.eval]
  have := below_bit (σ := σ) h i
  rw [e2]
  refine ⟨this.1, ?_⟩
  by_cases h1 : s.len ≤ i
  · simp [this.2 h1]
  · simp [bit_zeros, h1]

theorem bit_norm : ∀ (l : List Slice) (i : Nat), bit σ (norm l) i = bit σ l i
  | [], _ => rfl
  | s :: r, i => by simp only [norm_cons, bit_consNorm, bit, bit_norm r]

@[simp] theorem catEval_norm (l : List Slice) : catEval σ (norm l) = catEval σ l :=
  catEval_congr fun i _ => bit_norm l i

/-- Bit `i` of a piece of the given kind. -/
def Kind.bit (σ : Nat → W) (i : Nat) : Kind → Bool
  | .k b => b
  | .v id lo => (σ id).getLsbD (lo + i)

theorem kind_sound {s : Slice} {m : Nat} {k : Kind} (h : s.kind m = some k) (i : Nat) (hi : i < m) :
    (s.src.eval σ).getLsbD (s.lo + i) = k.bit σ i := by
  unfold Slice.kind at h
  split at h
  · cases h; simp [*, Atom.eval, Kind.bit]
  · rename_i v hv
    have e := testBit_piece v.toNat s.lo m i
    simp only [hi, decide_true, Bool.true_and, BitVec.testBit_toNat] at e
    simp only [beq_eq] at h
    rw [hv, Atom.eval, ← e]
    by_cases h0 : (v.toNat >>> s.lo) % 2 ^ m = 0
    · simp only [h0, decide_true, Bool.cond_true] at h; cases h; simp [h0, Kind.bit]
    · by_cases h1 : (v.toNat >>> s.lo) % 2 ^ m + 1 = 2 ^ m
      · simp only [h0, h1, decide_true, decide_false, Bool.cond_true, Bool.cond_false] at h; cases h
        have : (v.toNat >>> s.lo) % 2 ^ m = 2 ^ m - 1 := by omega
        simp [this, Kind.bit, Nat.testBit_two_pow_sub_one, hi]
      · simp [h0, h1] at h

def varBit (σ : Nat → W) (i : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (id, lo) => (σ id).getLsbD (lo + i)

theorem join_sound {o o' : Option (Nat × Nat)} {k : Kind} (h : Kind.join o k = some o') :
    (o.isSome → o' = o) ∧ (∀ i, k.bit σ i = k.at (varBit σ i o')) ∧ (∀ a b, k = .v a b → o'.isSome) := by
  unfold Kind.join at h
  split at h
  · cases h; simp [Kind.bit, Kind.at]
  · cases h; simp [Kind.bit, Kind.at, varBit]
  · rename_i j m i l
    simp only [beq_eq] at h
    by_cases e : i = j ∧ l = m
    · obtain ⟨rfl, rfl⟩ := e
      simp at h; subst h; simp [Kind.bit, Kind.at, varBit]
    · have : (decide (i = j) && decide (l = m)) = false := by simpa using e
      simp [this] at h

theorem at_keep {k : Kind} {o o' : Option (Nat × Nat)} (h1 : ∀ a b, k = .v a b → o.isSome) (h2 : o.isSome → o' = o) (i : Nat) :
    k.at (varBit σ i o) = k.at (varBit σ i o') := by
  cases k with
  | k b => rfl
  | v a b => rw [h2 (h1 a b rfl)]

theorem ternKinds_sound {imm m : Nat} {ka kb kc : Kind} {s : Slice} (h : ternKinds imm m ka kb kc = some s) (hm : m ≤ 64) :
    s.len = m ∧ ∀ i, i < m → (s.src.eval σ).getLsbD (s.lo + i) = ternAt imm (ka.bit σ i) (kb.bit σ i) (kc.bit σ i) := by
  unfold ternKinds at h
  split at h
  · cases h
  rename_i o ho
  obtain ⟨o2, ho2, h3⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨o1, h1, h2⟩ := Option.bind_eq_some_iff.1 ho2
  have j1 := join_sound (σ := σ) h1
  have j2 := join_sound (σ := σ) h2
  have j3 := join_sound (σ := σ) h3
  have key : ∀ i, ternAt imm (ka.bit σ i) (kb.bit σ i) (kc.bit σ i) =
      ternAt imm (ka.at (varBit σ i o)) (kb.at (varBit σ i o)) (kc.at (varBit σ i o)) := by
    intro i
    rw [j1.2.1, j2.2.1, j3.2.1, at_keep j2.2.2 j3.1, at_keep (o' := o) j1.2.2 fun h => by
        have := j2.1 h; subst this; exact j3.1 h]
  split at h
  · rename_i e0 e1
    cases h
    refine ⟨rfl, fun i hi => ?_⟩
    rw [key i]
    generalize varBit σ i _ = x
    cases x <;> simp [zeros, Atom.eval, *]
  · rename_i e0 e1
    cases h
    refine ⟨rfl, fun i hi => ?_⟩
    rw [key i]
    have : (-1 : W).getLsbD i = true := by
      rw [show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simp; omega
    generalize varBit σ i _ = x
    cases x <;> simp only [ones, Atom.eval, Nat.zero_add, *]
  · rename_i id l e0 e1
    cases h
    refine ⟨rfl, fun i hi => ?_⟩
    rw [key i]
    simp only [varBit, Atom.eval]
    cases (σ id).getLsbD (l + i) <;> simp [*]
  · cases h

theorem Kind.at_bit (k : Kind) (i : Nat) : k.at (k.bit σ i) = k.bit σ i := by cases k <;> rfl

theorem dropArg_sound (f : Bool → Bool → Bool → Bool) (ka kb kc : Kind) (i : Nat) :
    f ((dropArg f ka kb kc).bit σ i) (kb.bit σ i) (kc.bit σ i) = f (ka.bit σ i) (kb.bit σ i) (kc.bit σ i) := by
  unfold dropArg
  dsimp only
  rw [Bool.cond_eq_ite]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← kb.at_bit i, ← kc.at_bit i]
    cases ka.bit σ i
    · rfl
    · cases kb.bit σ i <;> cases kc.bit σ i <;> simp only [Kind.bit, h]
  · rfl

theorem ternChunk_sound {full : Bool} {imm m : Nat} {a b c s : Slice} (h : ternChunk full imm m a b c = some s) (hm : m ≤ 64) :
    s.len = m ∧ ∀ i, i < m → (s.src.eval σ).getLsbD (s.lo + i) =
      ternAt imm ((a.src.eval σ).getLsbD (a.lo + i)) ((b.src.eval σ).getLsbD (b.lo + i)) ((c.src.eval σ).getLsbD (c.lo + i)) := by
  unfold ternChunk at h
  split at h
  case h_2 => cases h
  rename_i ka kb kc ha hb hc
  cases full
  · have := ternKinds_sound (σ := σ) h hm
    exact ⟨this.1, fun i hi => by rw [this.2 i hi, kind_sound ha i hi, kind_sound hb i hi, kind_sound hc i hi]⟩
  · have := ternKinds_sound (σ := σ) h hm
    refine ⟨this.1, fun i hi => ?_⟩
    rw [this.2 i hi, kind_sound ha i hi, kind_sound hb i hi, kind_sound hc i hi,
      dropArg_sound (fun z x y => ternAt imm x y z), dropArg_sound (fun y x z => ternAt imm x y z), dropArg_sound (ternAt imm)]

theorem run_le (s : Slice) : s.run ≤ s.len := by
  unfold Slice.run
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

theorem ternZip_sound {full : Bool} {imm : Nat} : ∀ (f n : Nat) (a b c l : List Slice), ternZip full imm f n a b c = some l →
    ∀ i, i < n → bit σ l i = ternAt imm (bit σ a i) (bit σ b i) (bit σ c i) := by
  intro f
  induction f with
  | zero => intro n a b c l h; simp [ternZip] at h
  | succ f ih =>
    intro n a b c l h i hi
    match a, b, c with
    | [], _, _ => simp [ternZip] at h
    | _ :: _, [], _ => simp [ternZip] at h
    | _ :: _, _ :: _, [] => simp [ternZip] at h
    | a :: ra, b :: rb, c :: rc =>
      simp only [ternZip, beq_eq, blt_eq] at h
      have h1 := run_le a
      have h2 := run_le b
      have h3 := run_le c
      generalize hm : min n (min a.run (min b.run c.run)) = m at h
      have hm' : m ≤ n ∧ m ≤ a.len ∧ m ≤ b.len ∧ m ≤ c.len := by omega
      by_cases h0 : m = 0 ∨ 64 < m
      · have : (decide (m = 0) || decide (64 < m)) = true := by simpa using h0
        simp [this] at h
      have : (decide (m = 0) || decide (64 < m)) = false := by simpa using h0
      simp only [this, Bool.cond_false] at h
      split at h
      · cases h
      rename_i s hs
      have hs := ternChunk_sound (σ := σ) hs (by omega)
      have head : i < m → ∀ r, bit σ (s :: r) i = ternAt imm (bit σ (a :: ra) i) (bit σ (b :: rb) i) (bit σ (c :: rc) i) := by
        intro h r
        simp only [bit]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), hs.2 i h]
      by_cases e : m = n
      · simp only [e, decide_true, Bool.cond_true] at h; cases h
        exact head (by omega) _
      · simp only [e, decide_false, Bool.cond_false] at h
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
        by_cases him : i < m
        · exact head him _
        · have := ih _ _ _ _ _ hr (i - m) (by omega)
          simp only [bit_skip, show m + (i - m) = i by omega] at this
          rw [← this, bit, ite_eq_right (by omega), hs.1]

theorem ternSlices_bit {full : Bool} {imm : Nat} {a b c l : List Slice} (h : ternSlices full imm a b c = some l) (i : Nat) (hi : i < 64) :
    bit σ l i = ternAt imm ((catEval σ a).getLsbD i) ((catEval σ b).getLsbD i) ((catEval σ c).getLsbD i) := by
  rw [ternZip_sound _ _ _ _ _ _ h i hi]
  simp [bit_fit, catEval_bit]

theorem tern_bit (imm : Nat) (a b c : W) (i : Nat) (hi : i < 64) :
    (Op.eval (.tern imm) a b c).getLsbD i = ternAt imm (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) := by
  have : ∀ k (m : W), (ternBit imm k m).getLsbD i = (imm.testBit k && m.getLsbD i) := by
    intro k m; unfold ternBit; split <;> simp [*]
  simp only [Op.eval, BitVec.getLsbD_or, this, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, ternAt]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> simp

end Isa.Sym
