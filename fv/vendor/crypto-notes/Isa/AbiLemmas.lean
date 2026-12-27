import Isa.Abi
/-! # Lemmas on memory words, runs and association lists -/
namespace Isa.Abi
open Isa Core X86

theorem readNat_lt (m : Mem) (a : W) (n : Nat) : m.readNat a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [Mem.readNat]
  | succ n ih =>
    have := ih (a + 1); have := (m a).isLt
    simp only [Mem.readNat, Nat.pow_succ]; omega

theorem ofNat_succ (a : W) (j : Nat) : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : W)]; rfl

theorem readNat_byte (m : Mem) (a : W) (n j : Nat) (h : j < n) :
    (m.readNat a n >>> (8 * j)) % 256 = (m (a + BitVec.ofNat 64 j)).toNat := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    have hb := (m a).isLt
    cases j with
    | zero => simp [Mem.readNat]; omega
    | succ j =>
      have := ih (a + 1) j (by omega)
      rw [ofNat_succ] at this
      rw [← this, Mem.readNat, show 8 * (j + 1) = 8 + 8 * j by omega, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]; omega

theorem readNat_congr (m m' : Mem) (a a' : W) (n : Nat)
    (h : ∀ j, j < n → m (a + BitVec.ofNat 64 j) = m' (a' + BitVec.ofNat 64 j)) :
    m.readNat a n = m'.readNat a' n := by
  induction n generalizing a a' with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp at h0
    rw [Mem.readNat, Mem.readNat, h0, ih (a + 1) (a' + 1)]
    intro j hj
    rw [ofNat_succ, ofNat_succ]; exact h _ (by omega)

theorem add_ofNat (a : W) (i j : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem word_toNat (m : Mem) (a : W) (size k : Nat) :
    (m.word a size k).toNat = m.readNat (a + BitVec.ofNat 64 (8 * k)) (min 8 (size - 8 * k)) := by
  have h := readNat_lt m (a + BitVec.ofNat 64 (8 * k)) (min 8 (size - 8 * k))
  have : 256 ^ (min 8 (size - 8 * k)) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [Mem.word, BitVec.toNat_ofNat]
  omega

theorem byteOf_one (w : W) (j : Nat) (h : j < 8) : (byteOf [w] j).toNat = (w.toNat >>> (8 * j)) % 256 := by
  simp [byteOf, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem word_byte (m : Mem) (a : W) (size k j : Nat) (hj : j < 8) (h : 8 * k + j < size) :
    m (a + BitVec.ofNat 64 (8 * k + j)) = byteOf [m.word a size k] j := by
  apply BitVec.eq_of_toNat_eq
  rw [byteOf_one _ _ hj, word_toNat, readNat_byte _ _ _ _ (by omega), add_ofNat]

theorem word_congr (m m' : Mem) (a a' : W) (size k : Nat)
    (h : ∀ j, j < 8 → 8 * k + j < size → m (a + BitVec.ofNat 64 (8 * k + j)) = m' (a' + BitVec.ofNat 64 (8 * k + j))) :
    m.word a size k = m'.word a' size k := by
  unfold Mem.word
  rw [readNat_congr m m' _ (a' + BitVec.ofNat 64 (8 * k))]
  intro j hj
  rw [add_ofNat, add_ofNat]; exact h _ (by omega) (by omega)

theorem eq_of_bytes (v w : W) (h : ∀ j, j < 8 → byteOf [v] j = byteOf [w] j) : v = w := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt; have hw := w.isLt
  have e : ∀ j, j < 8 → (v.toNat >>> (8 * j)) % 256 = (w.toNat >>> (8 * j)) % 256 := fun j hj => by
    rw [← byteOf_one _ _ hj, ← byteOf_one _ _ hj, h j hj]
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  have e4 := e 4 (by omega); have e5 := e 5 (by omega); have e6 := e 6 (by omega); have e7 := e 7 (by omega)
  simp only [Nat.shiftRight_eq_div_pow] at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem byteOf_cell (ws : List W) (o : Nat) : byteOf ws o = byteOf [ws.getD (o / 8) 0] (o % 8) := by
  have : o % 8 / 8 = 0 := by omega
  simp [byteOf, this]

theorem run_append (env : Env) (n k : Nat) (u : Nat → Loc → W) (s s1 s2 : State) (t1 t2 : List Event)
    (h1 : run env n u s = some (s1, t1)) (h2 : run env k (fun t => u (t + n)) s1 = some (s2, t2)) :
    run env (n + k) u s = some (s2, t1 ++ t2) := by
  induction n generalizing u s t1 with
  | zero => simp [run] at h1; obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [run] at h1 ⊢
    split at h1
    · simp at h1
    · rename_i s' e he
      split at h1
      · simp at h1
      · rename_i s'' es hr
        simp at h1; obtain ⟨rfl, rfl⟩ := h1
        rw [ih _ _ _ hr h2]; rfl

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e r ih =>
    obtain ⟨x, y⟩ := e
    simp only [List.lookup_cons] at h
    split at h
    · rename_i he; simp at he h; simp [he, h]
    · simp [ih h]

theorem lookup_none {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} (h : l.lookup a = none) (b : β) : (a, b) ∉ l := by
  induction l with
  | nil => simp
  | cons e r ih =>
    obtain ⟨x, y⟩ := e
    simp only [List.lookup_cons] at h
    split at h
    · simp at h
    · rename_i he; simp at he; simp [he, ih h]

/-- With distinct inputs, the place of an input is the one named in the list. -/
theorem placeOf_eq {c : Contract} (h : inpsDistinct c.pre = true) {P : Place} {i : Nat} (hm : (P, Val.inp i) ∈ c.pre) :
    c.placeOf i = some P := by
  unfold Contract.placeOf
  simp only [inpsDistinct, decide_eq_true_eq] at h
  generalize c.pre = l at *
  induction l with
  | nil => simp at hm
  | cons e r ih =>
    obtain ⟨Q, v⟩ := e
    simp only [List.find?_cons]
    by_cases hv : v = .inp i
    · subst hv
      simp only [List.mem_cons, Prod.mk.injEq, and_true] at hm
      rcases hm with rfl | hm
      · simp
      · simp only [List.filterMap_cons, Val.inp?, List.nodup_cons] at h
        exact (h.1 (List.mem_filterMap.2 ⟨(P, Val.inp i), hm, rfl⟩)).elim
    · have : (v == Val.inp i) = false := by simpa using hv
      simp only [this]
      refine ih ?_ ?_
      rotate_left
      · rw [List.filterMap_cons] at h
        split at h
        · exact h
        · exact (List.nodup_cons.1 h).2
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨_, h2⟩ | hm
        · exact absurd h2.symm hv
        · exact hm

theorem placeOf_mem {c : Contract} {P : Place} {i : Nat} (h : c.placeOf i = some P) : (P, Val.inp i) ∈ c.pre := by
  unfold Contract.placeOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨Q, v⟩, h1, rfl⟩ := h
  have := List.find?_some h1
  have hm := List.mem_of_find?_eq_some h1
  simp at this; subst this; exact hm

end Isa.Abi
