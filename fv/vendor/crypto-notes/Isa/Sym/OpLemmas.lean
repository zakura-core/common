import Isa.Sym.Value
/-! # Lemmas on the builder, residues of addresses and the word operations -/
namespace Isa.Sym

theorem nbeq {a b : Nat} : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false]; cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h

theorem nble {a b : Nat} : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.ble_eq]
  · simp only [h, decide_false]; cases e : Nat.ble a b; rfl; exact absurd (Nat.le_of_ble_eq_true e) h

/-! ## The builder -/

def widths : List Stmt → Nat
  | [] => 0
  | s :: r => s.width + widths r

theorem widths_append : ∀ a b : List Stmt, widths (a ++ b) = widths a + widths b
  | [], b => by simp [widths]
  | s :: a, b => by simp [widths, widths_append a b, Nat.add_assoc]

theorem sat_append {F : Calls} {σ : Nat → W} : ∀ (a b : List Stmt) (i : Nat),
    Sat F σ i (a ++ b) ↔ Sat F σ i a ∧ Sat F σ (i + widths a) b
  | [], b, i => by simp [Sat, widths]
  | s :: a, b, i => by simp [Sat, widths, sat_append a b, and_assoc, Nat.add_assoc]

theorem chain_sat {F : Calls} {σ : Nat → W} {base : Nat} : ∀ (rev : List (Nat × Stmt)) (next : Nat),
    Chain base rev next → next = base + widths (rev.map (·.2)).reverse ∧
      (Sat F σ base (rev.map (·.2)).reverse → ∀ e ∈ rev, e.2.Sat F σ e.1)
  | [], next, h => by simpa [Chain, widths] using h
  | (i, s) :: r, next, h => by
    obtain ⟨h1, h2⟩ := chain_sat (F := F) (σ := σ) r i h.2
    simp only [List.map_cons, List.reverse_cons, widths_append, sat_append]
    refine ⟨by rw [h.1, h1]; simp [widths, Nat.add_assoc], fun hs e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · have := hs.2.1; rw [← h1] at this; exact this
    · exact h2 hs.1 e he

theorem Bld.holds_of_sat' {F σ} (b : Bld) (h : Sat F σ b.base b.body) (k : Ok F σ b.body) : b.Holds F σ :=
  fun e he => ⟨(chain_sat b.rev b.next b.inv.chain).2 h e he,
    k _ (by simp only [Bld.body, List.mem_reverse]; exact List.mem_map_of_mem he)⟩

theorem Bld.next_eq (b : Bld) : b.next = b.base + widths b.body :=
  (chain_sat (F := ⟨fun _ _ => [], fun _ _ => True⟩) (σ := fun _ => 0) b.rev b.next b.inv.chain).1

theorem Atom.eq_of_same {a b : Atom} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Atom.same, nbeq, decide_eq_true_eq, reduceCtorEq] at h
  · rw [BitVec.eq_of_toNat_eq h]
  · rw [h]

theorem Slice.eq_of_same {s t : Slice} (h : s.same t = true) : s = t := by
  cases s; cases t
  simp only [Slice.same, kif_eq, nbeq, Bool.cond_eq_ite, decide_eq_true_eq] at h
  split at h
  · split at h
    · simp_all [Atom.eq_of_same ‹_›]
    · cases h
  · cases h

theorem eq_of_sameSlices {l r : List Slice} (h : sameSlices l r = true) : l = r := by
  rw [sameSlices_eq] at h
  induction l generalizing r with
  | nil => cases r; rfl; cases h
  | cons s l ih =>
    cases r with
    | nil => cases h
    | cons t r =>
      rw [sameSlicesC] at h
      cases e : s.same t <;> rw [e] at h
      · cases h
      · rw [Slice.eq_of_same e, ih h]

theorem eq_of_sameAtoms : ∀ {l r : List Atom}, sameAtoms l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    simp only [sameAtoms, Bool.and_eq_true] at h
    rw [Atom.eq_of_same h.1, eq_of_sameAtoms h.2]

theorem Stmt.eq_of_same {s t : Stmt} (h : s.same t = true) : s = t := by
  unfold Stmt.same at h
  split at h
  · rename_i a b c _ a' b' c'
    cases e1 : a.same a' <;> rw [e1] at h
    · cases h
    cases e2 : b.same b' <;> rw [e2] at h
    · cases h
    cases e3 : c.same c' <;> rw [e3] at h
    · cases h
    rw [Atom.eq_of_same e1, Atom.eq_of_same e2, Atom.eq_of_same e3, of_decide_eq_true h]
  · rw [eq_of_sameSlices h]
  · simp only [Bool.and_eq_true] at h
    rw [Atom.eq_of_same h.1, eq_of_sameAtoms h.2]
  · simp only [Bool.and_eq_true, nbeq, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, eq_of_sameAtoms h.2]
  · cases h

theorem findStmt_mem {s : Stmt} {l : List (Nat × Stmt)} {i : Nat} (h : findStmt s l = some i) : (i, s) ∈ l := by
  rw [findStmt_eq] at h
  induction l with
  | nil => cases h
  | cons e r ih =>
    rw [findStmtC] at h
    cases e1 : s.same e.2 <;> rw [e1] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · cases h; rw [Stmt.eq_of_same e1]; exact List.mem_cons_self ..

theorem Bld.add_spec (b : Bld) (s k m w) :
    (b.add s k m w).2.rev = ((b.add s k m w).1, s) :: b.rev ∧ (b.add s k m w).2.base = b.base := by
  unfold Bld.add
  cases s.isFlag <;> exact ⟨rfl, rfl⟩

theorem Bld.fresh_spec (b : Bld) (s k) :
    (b.fresh s k).2.rev = ((b.fresh s k).1, s) :: b.rev ∧ (b.fresh s k).2.base = b.base := by
  unfold Bld.fresh
  split
  · exact b.add_spec ..
  · exact b.add_spec ..
  · cases Nat.beq _ b.next <;> exact b.add_spec ..

theorem Bld.lookup_spec (b : Bld) (s k) : ((b.lookup s k).1, s) ∈ (b.lookup s k).2.rev ∧
    (b.lookup s k).2.base = b.base ∧ ∀ e ∈ b.rev, e ∈ (b.lookup s k).2.rev := by
  unfold Bld.lookup
  split
  · exact ⟨b.inv.memo k _ (findStmt_mem ‹_›), rfl, fun _ => id⟩
  · rw [(b.fresh_spec s k).1]
    exact ⟨List.mem_cons_self .., (b.fresh_spec s k).2, fun _ => List.mem_cons_of_mem _⟩

theorem Bld.node_spec (b : Bld) (s : Stmt) : ((b.node s).1, s) ∈ (b.node s).2.rev ∧
    (b.node s).2.base = b.base ∧ ∀ e ∈ b.rev, e ∈ (b.node s).2.rev := by
  unfold Bld.node
  split
  · exact b.lookup_spec ..
  · rename_i e r he
    cases e1 : s.same e.2
    · exact b.lookup_spec ..
    · exact ⟨by rw [Stmt.eq_of_same e1, he]; exact List.mem_cons_self .., rfl, fun _ => id⟩

theorem Bld.node_le (b : Bld) (s : Stmt) : b.le (b.node s).2 :=
  ⟨(b.node_spec s).2.1, fun _ _ h e he => h e ((b.node_spec s).2.2 e he)⟩

theorem Bld.node_sat {F σ} {b : Bld} {s : Stmt} : (b.node s).2.Holds F σ → s.Sat F σ (b.node s).1 :=
  fun h => (h _ (b.node_spec s).1).1

/-! ## Residues of addresses -/

theorem residue_sound {k : Aligns} {β : Nat → W} {b : Nat} {o : W} {m r : Nat} (hk : k.Ok β)
    (h : residue k b o m = some r) : (β b + o).toNat % m = r := by
  unfold residue at h
  by_cases hm : 2 ^ 64 % m = 0
  · simp only [nbeq, hm, decide_true, Bool.cond_true] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := hk a (List.mem_of_find?_eq_some ha)
    have h2 := List.find?_some ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨rfl, h2⟩ := h2
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm), ← h1,
      Nat.add_mod (_ % a.2.1), Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h2), ← Nat.add_mod]
  · simp [nbeq, hm] at h

theorem residueOk_sound' {k : Aligns} {β b o m r} (hk : k.Ok β) (h : residueOk k b o m r = true) :
    (β b + o).toNat % m = r := by
  unfold residueOk at h
  simp only [nbeq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Nat.mod_one _
  · split at h
    · rename_i r' hr
      rw [residue_sound hk hr]; simpa using h
    · cases h

/-! ## Operations -/

theorem Op.comm_sound {o : Op} (h : o.comm = true) (a b c : W) : o.eval a b c = o.eval b a c := by
  cases o <;> first | (cases h; done) | skip
  all_goals simp only [Op.eval]
  all_goals first
    | exact BitVec.add_comm _ _
    | exact BitVec.mul_comm _ _
    | exact BitVec.and_comm _ _
    | exact BitVec.or_comm _ _
    | exact BitVec.xor_comm _ _
    | rw [BitVec.add_comm a b]
    | rw [Nat.add_comm (a.toNat % _)]
    | rw [Int.add_comm (a.sval _)]
    | rw [Nat.mul_comm]
    | rw [Int.mul_comm]

theorem Op.reads_le (o : Op) : o.reads.1 ≤ 64 ∧ o.reads.2.1 ≤ 64 ∧ o.reads.2.2 ≤ 64 := by
  cases o <;> simp only [Op.reads] <;> omega

theorem eq_of_mod64 {a b : W} (h : a.toNat % 2 ^ 64 = b.toNat % 2 ^ 64) : a = b := by
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact BitVec.eq_of_toNat_eq h

theorem mod_of_min {a b : W} {w : Nat} (h : a.toNat % 2 ^ min w 64 = b.toNat % 2 ^ min w 64) :
    a.toNat % 2 ^ w = b.toNat % 2 ^ w := by
  by_cases hw : w ≤ 64
  · rwa [Nat.min_eq_left hw] at h
  · rw [Nat.min_eq_right (by omega)] at h; rw [eq_of_mod64 h]

theorem sval_congr {a b : W} {w : Nat} (h : a.toNat % 2 ^ w = b.toNat % 2 ^ w) : a.sval w = b.sval w := by
  simp only [W.sval, h]

theorem and_one_congr {a b : W} (h : a.toNat % 2 ^ 1 = b.toNat % 2 ^ 1) : a &&& 1 = b &&& 1 := by
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_and, Nat.and_one_is_mod] using h

theorem Op.reads_sound {o : Op} {a a' b b' c c' : W}
    (ha : a.toNat % 2 ^ o.reads.1 = a'.toNat % 2 ^ o.reads.1)
    (hb : b.toNat % 2 ^ o.reads.2.1 = b'.toNat % 2 ^ o.reads.2.1)
    (hc : c.toNat % 2 ^ o.reads.2.2 = c'.toNat % 2 ^ o.reads.2.2) : o.eval a b c = o.eval a' b' c' := by
  cases o <;> simp only [Op.reads] at ha hb hc
  case adc | sbb => simp only [Op.eval, eq_of_mod64 ha, eq_of_mod64 hb, and_one_congr hc]
  case carry | borrow =>
    rw [Nat.pow_one] at hc
    simp only [Op.eval, mod_of_min ha, mod_of_min hb, hc]
  case ovfAdd | ovfSub =>
    rw [Nat.pow_one] at hc
    simp only [Op.eval]
    rw [sval_congr (mod_of_min ha), sval_congr (mod_of_min hb), hc]
  case sext => simp only [Op.eval, W.sval, mod_of_min ha]
  case mul52lo | mul52hi | mul32u | mul32s => simp only [Op.eval, W.sval, ha, hb]
  all_goals first
    | (rw [eq_of_mod64 ha, eq_of_mod64 hb, eq_of_mod64 hc]; done)
    | (rw [eq_of_mod64 ha, eq_of_mod64 hb]; rfl)
    | (rw [eq_of_mod64 ha]; rfl)

/-! ## Masks -/

theorem mask?_sound {m : W} {lo len : Nat} (h : mask? m = some (lo, len)) :
    m.toNat = 2 ^ lo * (2 ^ len - 1) ∧ lo + len ≤ 64 := by
  unfold mask? at h
  dsimp only at h
  generalize Nat.log2 (Nat.xor m.toNat (Nat.sub m.toNat 1)) = l at h
  generalize Nat.sub (Nat.succ (Nat.log2 m.toNat)) l = n at h
  cases e1 : Nat.beq m.toNat (Nat.mul (Nat.pow 2 l) (Nat.sub (Nat.pow 2 n) 1)) <;> rw [e1] at h
  · cases h
  cases e2 : Nat.ble (Nat.add l n) 64 <;> rw [e2] at h
  · cases h
  cases h
  exact ⟨Nat.eq_of_beq_eq_true e1, Nat.le_of_ble_eq_true e2⟩

theorem testBit_digit (b y i : Nat) (hb : b < 2) :
    (b + 2 * y).testBit i = if i = 0 then decide (b = 1) else y.testBit (i - 1) := by
  cases i with
  | zero => simp [Nat.testBit_zero]; omega
  | succ i => simp [Nat.testBit_succ, show (b + 2 * y) / 2 = y by omega]

theorem testBit_half (x i : Nat) : (x / 2).testBit i = x.testBit (i + 1) := (Nat.testBit_succ ..).symm

theorem mask_cases (lo len : Nat) :
    (len = 0 → 2 ^ lo * (2 ^ len - 1) = 0) ∧
    (∀ l, lo = l + 1 → 2 ^ lo * (2 ^ len - 1) % 2 = 0 ∧ 2 ^ lo * (2 ^ len - 1) / 2 = 2 ^ l * (2 ^ len - 1)) ∧
    (∀ k, lo = 0 → len = k + 1 → 2 ^ lo * (2 ^ len - 1) % 2 = 1 ∧ 2 ^ lo * (2 ^ len - 1) / 2 = 2 ^ 0 * (2 ^ k - 1)) := by
  refine ⟨fun h => by simp [h], fun l h => ?_, fun k h1 h2 => ?_⟩
  · subst h
    rw [Nat.pow_succ, Nat.mul_right_comm]
    generalize 2 ^ l * (2 ^ len - 1) = t
    omega
  · subst h1 h2
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega

theorem pdepAux_zero : ∀ n x, pdepAux n x 0 = 0
  | 0, _ => rfl
  | n + 1, x => by simp [pdepAux, pdepAux_zero n]

theorem pextAux_zero : ∀ n x, pextAux n x 0 = 0
  | 0, _ => rfl
  | n + 1, x => by simp [pextAux, pextAux_zero n]

theorem pdepAux_mask : ∀ (n x lo len i : Nat), lo + len ≤ n →
    (pdepAux n x (2 ^ lo * (2 ^ len - 1))).testBit i = (decide (lo ≤ i ∧ i < lo + len) && x.testBit (i - lo))
  | 0, x, lo, len, i, h => by simp [pdepAux]; omega
  | n + 1, x, lo, len, i, h => by
    obtain ⟨h0, h1, h2⟩ := mask_cases lo len
    match lo, len with
    | lo, 0 => rw [h0 rfl, pdepAux_zero]; simp; omega
    | l + 1, len =>
      obtain ⟨e1, e2⟩ := h1 l rfl
      rw [pdepAux, ite_eq_right (by omega), e2, ← Nat.zero_add (2 * _), testBit_digit _ _ _ (by omega)]
      split
      · simp; omega
      · rw [pdepAux_mask n x l len _ (by omega)]
        congr 1
        · exact decide_eq_decide.2 (by omega)
        · congr 1; omega
    | 0, k + 1 =>
      obtain ⟨e1, e2⟩ := h2 k rfl rfl
      rw [pdepAux, ite_eq_left e1, e2, testBit_digit _ _ _ (by omega)]
      split
      · subst i; simp [Nat.testBit_zero]
      · rw [pdepAux_mask n _ 0 k _ (by omega), testBit_half]
        congr 1
        · simp; omega
        · congr 1; omega

theorem pextAux_mask : ∀ (n x lo len i : Nat), lo + len ≤ n →
    (pextAux n x (2 ^ lo * (2 ^ len - 1))).testBit i = (decide (i < len) && x.testBit (lo + i))
  | 0, x, lo, len, i, h => by simp [pextAux]; omega
  | n + 1, x, lo, len, i, h => by
    obtain ⟨h0, h1, h2⟩ := mask_cases lo len
    match lo, len with
    | lo, 0 => rw [h0 rfl, pextAux_zero]; simp
    | l + 1, len =>
      obtain ⟨e1, e2⟩ := h1 l rfl
      rw [pextAux, ite_eq_right (by omega), e2, pextAux_mask n _ l len _ (by omega), testBit_half]
      congr 2; omega
    | 0, k + 1 =>
      obtain ⟨e1, e2⟩ := h2 k rfl rfl
      rw [pextAux, ite_eq_left e1, e2, testBit_digit _ _ _ (by omega)]
      split
      · subst i; simp [Nat.testBit_zero]
      · rw [pextAux_mask n _ 0 k _ (by omega), testBit_half]
        congr 1
        · simp; omega
        · congr 1; omega

theorem pdep_mask {m a z : W} {lo len : Nat} (h : mask? m = some (lo, len)) (i : Nat) :
    (Op.eval .pdep a m z).getLsbD i = (decide (lo ≤ i ∧ i < lo + len) && a.getLsbD (i - lo)) := by
  obtain ⟨h1, h2⟩ := mask?_sound h
  simp only [Op.eval, BitVec.getLsbD_ofNat, h1, pdepAux_mask _ _ _ _ _ h2, BitVec.testBit_toNat]
  by_cases e : lo ≤ i ∧ i < lo + len
  · simp [show i < 64 by omega]
  · simp [e]

theorem pext_mask {m a z : W} {lo len : Nat} (h : mask? m = some (lo, len)) (i : Nat) :
    (Op.eval .pext a m z).getLsbD i = (decide (i < len) && a.getLsbD (lo + i)) := by
  obtain ⟨h1, h2⟩ := mask?_sound h
  simp only [Op.eval, BitVec.getLsbD_ofNat, h1, pextAux_mask _ _ _ _ _ h2, BitVec.testBit_toNat]
  by_cases e : i < len
  · simp [show i < 64 by omega]
  · simp [e]

theorem mul_pow {m : W} {k : Nat} (h : mask? m = some (k, 1)) (a : W) : a * m = a <<< k := by
  obtain ⟨h1, _⟩ := mask?_sound h
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]

theorem mask_bit {m : W} {lo len : Nat} (h : mask? m = some (lo, len)) (i : Nat) :
    m.getLsbD i = decide (lo ≤ i ∧ i < lo + len) := by
  obtain ⟨h1, _⟩ := mask?_sound h
  rw [← BitVec.testBit_toNat, h1, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases e : lo ≤ i
  · simp only [ge_iff_le, e, decide_true, Bool.true_and, true_and]; exact decide_eq_decide.2 (by omega)
  · simp [e]

/-! ## Addresses -/

theorem and_high_mask {m x : W} {lo len : Nat} (h : mask? m = some (lo, len)) (e : lo + len = 64) :
    x &&& m = x - BitVec.ofNat 64 (x.toNat % 2 ^ lo) := by
  have hx := x.isLt
  have h1 : x.toNat % 2 ^ lo ≤ x.toNat := Nat.mod_le _ _
  have h2 : (x - BitVec.ofNat 64 (x.toNat % 2 ^ lo)).toNat = 2 ^ lo * (x.toNat / 2 ^ lo) := by
    have := Nat.div_add_mod x.toNat (2 ^ lo)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    generalize 2 ^ lo * (x.toNat / 2 ^ lo) = q at *
    generalize x.toNat % 2 ^ lo = r at *
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, mask_bit h, ← BitVec.testBit_toNat (x - _), h2, Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  by_cases h3 : lo ≤ i
  · simp [h3, show i < lo + len by omega, show i - lo + lo = i by omega]
  · simp [h3]

theorem and_low_mask {m x : W} {lo len : Nat} (h : mask? m = some (lo, len)) :
    x &&& m = BitVec.ofNat 64 (x.toNat % 2 ^ (lo + len)) &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, mask_bit h, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
  by_cases h3 : i < lo + len <;> simp [h3, hi]

theorem ext_low (x : W) (lo len : Nat) : x.ext lo len = W.ext (BitVec.ofNat 64 (x.toNat % 2 ^ (lo + len))) lo len := by
  have : x.toNat % 2 ^ (lo + len) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  unfold W.ext
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < len <;> simp [h]

theorem ext_all (x : W) {len : Nat} (h : 64 ≤ len) : x.ext 0 len = x := by
  unfold W.ext
  rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))]
  simp

theorem is_bif {cx : Ctx} {c : Bool} {s : SV} {w : W} (h : c = true → s.Is cx w) : (bif c then s else .poison).Is cx w := by
  cases c
  · trivial
  · exact h rfl

theorem is_bif2 {cx : Ctx} {c : Bool} {s t : SV} {w : W} (h : c = true → s.Is cx w) (k : t.Is cx w) :
    (bif c then s else t).Is cx w := by
  cases c
  · exact k
  · exact h rfl

theorem toNat_zero {v : W} (h : Nat.beq v.toNat 0 = true) : v = 0 :=
  BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)

theorem cpOf_sound {cx : Ctx} {i : Nat} {o w : W} (h : w = cx.env.sym (.code i) + o) : (cpOf i o).Is cx w :=
  is_bif2 (fun e => by simpa [SV.Is, toNat_zero e] using h) h

theorem mkCp_sound {o : Op} {x y : SV} {cx : Ctx} {u v w : W} (hx : x.Is cx u) (hy : y.Is cx v) :
    (mkCp o x y).Is cx (o.eval u v w) := by
  unfold mkCp
  split
  all_goals try simp only [SV.Is] at hx hy
  iterate 6
    subst hx hy
    exact cpOf_sound (by simp only [Op.eval] <;> bv_omega)
  iterate 4
    subst hx hy
    exact is_bif fun h => by rw [Nat.eq_of_beq_eq_true h]; simp only [SV.Is, Op.eval]; bv_omega
  · subst hx
    exact is_bif fun e => by
      simp only [Bool.and_eq_true, nbeq, nble, decide_eq_true_eq] at e
      simp only [SV.Is, Op.eval, e.1, ext_all _ e.2]
  · trivial

theorem mkPtr_sound {k : Aligns} {o : Op} {x y z : SV} {cx : Ctx} {u v w : W} (hk : k.Ok cx.β)
    (hx : x.Is cx u) (hy : y.Is cx v) (hz : z.Is cx w) : (mkPtr k o x y z).Is cx (o.eval u v w) := by
  unfold mkPtr
  split
  all_goals try simp only [SV.Is] at hx hy
  · subst hx hy; exact BitVec.add_assoc _ _ _
  · subst hx hy; simp only [SV.Is, Op.eval]; rw [BitVec.add_comm, BitVec.add_assoc]
  · simp only [SV.Is] at hz; subst hx hy hz; simp only [SV.Is, Op.eval, BitVec.add_assoc]
  · subst hx hy; simp only [SV.Is, Op.eval, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · subst hx hy
    exact is_bif fun h => by
      rw [Nat.eq_of_beq_eq_true h]; simp only [SV.Is, Op.eval]; bv_omega
  · subst hx hy
    exact is_bif fun h => by
      simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h.2)]
      simp [SV.Is, Op.eval]
  · subst hx hy
    split
    · rename_i lo len hm
      by_cases e : lo + len = 64
      · simp only [nbeq, e, decide_true, Bool.cond_true]
        split
        · rename_i r hr
          simp only [SV.Is, Op.eval]
          rw [and_high_mask hm e, residue_sound hk hr, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        · trivial
      · simp only [nbeq, e, decide_false, Bool.cond_false]
        split
        · rename_i r hr
          simp only [SV.Is, Op.eval]
          rw [and_low_mask hm, residue_sound hk hr]
        · trivial
    · trivial
  · subst hx
    refine is_bif2 (fun e => ?_) ?_
    · simp only [Bool.and_eq_true, nbeq, nble, decide_eq_true_eq] at e
      simp only [SV.Is, Op.eval, e.1, ext_all _ e.2]
    · split
      · rename_i r hr
        simp only [SV.Is, Op.eval]
        rw [ext_low, residue_sound hk hr]
      · trivial
  · subst hx
    exact is_bif fun e => by
      simp only [Bool.and_eq_true, nbeq, nble, decide_eq_true_eq] at e
      simp only [SV.Is, Op.eval, e.1, ext_all _ e.2]
  · subst hx
    exact is_bif fun e => by
      simp only [Bool.and_eq_true, nbeq, nble, decide_eq_true_eq] at e
      simp only [SV.Is, Op.eval, e.1, ext_all _ e.2]
  · subst hy; exact is_bif fun h => by simp [SV.Is, Op.eval, toNat_zero h]
  · subst hx; exact is_bif fun h => by simp [SV.Is, Op.eval, toNat_zero h]
  · refine is_bif2 (fun e => ?_) (is_bif fun h => ?_)
    · rw [Nat.eq_of_beq_eq_true e]; simp [SV.Is, Op.eval, ternBit]
    · rw [Nat.eq_of_beq_eq_true h]
      simp only [SV.Is, Op.eval]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have e1 : (-1 : W).getLsbD j = true := by
        rw [show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; exact decide_eq_true hj
      have t : ∀ k m, k < 8 → ternBit 255 k m = m := by
        intro k m hk
        have : Nat.testBit 255 k = true := by
          rw [show 255 = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hk
        simp [ternBit, this]
      rw [e1, t 0 _ (by omega), t 1 _ (by omega), t 2 _ (by omega), t 3 _ (by omega), t 4 _ (by omega),
        t 5 _ (by omega), t 6 _ (by omega), t 7 _ (by omega)]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj]
      cases u.getLsbD j <;> cases v.getLsbD j <;> cases w.getLsbD j <;> simp
  · exact mkCp_sound hx hy

end Isa.Sym
