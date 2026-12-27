import Isa.Contract
/-!
# Bits and bytes of memory words

Facts about the concrete memory only: bits of loaded words, splitting of stores, distinct addresses.
-/
namespace Isa
open Core X86
set_option linter.deprecated false

theorem W.ext_bit (x : W) (lo len i : Nat) :
    (x.ext lo len).getLsbD i = (decide (i < 64) && (decide (i < len) && x.getLsbD (lo + i))) := by
  rw [W.ext, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; rfl

theorem byteOf_bit (ws : List W) (j i : Nat) :
    (byteOf ws j).getLsbD i = (decide (i < 8) && (ws.getD (j / 8) 0).getLsbD (8 * (j % 8) + i)) := by
  rw [byteOf, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]; rfl

theorem readNat_bit (m : Mem) (n : Nat) : ∀ (a : W) (i : Nat),
    (m.readNat a n).testBit i = (decide (i < 8 * n) && (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  induction n with
  | zero => intro a i; simp [Mem.readNat]
  | succ n ih =>
    intro a i
    have hlt : (m a).toNat < 2 ^ 8 := (m a).isLt
    have : m.readNat a (n + 1) = 2 ^ 8 * m.readNat (a + 1) n + (m a).toNat := by
      simp [Mem.readNat]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]
    split
    · rename_i h
      have h0 : i / 8 = 0 := by omega
      have h1 : i % 8 = i := by omega
      have h2 : i < 8 * (n + 1) := by omega
      simp [h0, h1, h2, BitVec.getLsbD]
    · rename_i h
      rw [ih]
      have h0 : i / 8 = (i - 8) / 8 + 1 := by omega
      have h1 : (i - 8) % 8 = i % 8 := by omega
      have h2 : (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) := by omega
      have h3 : a + 1 + BitVec.ofNat 64 ((i - 8) / 8) = a + BitVec.ofNat 64 (i / 8) := by
        rw [h0, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1]; rfl
      rw [h1, h3]; simp [h2]

theorem addr_add (β : Nat → W) (b o j : Nat) : addr β b o + BitVec.ofNat 64 j = addr β b (o + j) := by
  simp [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem addr_toNat (β : Nat → W) (b : Nat) (off : W) : addr β b off.toNat = β b + off := by
  simp [addr]

/-- The `len` bytes at offset `o`, as a word. -/
def rd (m : Mem) (β : Nat → W) (b o len : Nat) : W := BitVec.ofNat 64 (m.readNat (addr β b o) len)

theorem word_eq_rd (m : Mem) (β : Nat → W) (b o size i : Nat) :
    m.word (addr β b o) size i = rd m β b (o + 8 * i) (min 8 (size - 8 * i)) := by
  simp [Mem.word, rd, addr_add]

theorem rd_bit (m : Mem) (β : Nat → W) (b o len i : Nat) :
    (rd m β b o len).getLsbD i =
      (decide (i < 64) && (decide (i < 8 * len) && (m (addr β b (o + i / 8))).getLsbD (i % 8))) := by
  simp only [rd, BitVec.getLsbD_ofNat, readNat_bit, addr_add]

/-- Byte `j` of a word. -/
def W.byte (w : W) (j : Nat) : Byte := byteOf [w] j

theorem W.byte_bit (w : W) (j i : Nat) (h : j < 8) :
    (byteOf [w] j).getLsbD i = (decide (i < 8) && w.getLsbD (8 * j + i)) := by
  rw [byteOf_bit]
  have h0 : j / 8 = 0 := by omega
  have h1 : j % 8 = j := by omega
  simp [h0, h1]

theorem byteOf_rd (m : Mem) (β : Nat → W) (b o len j : Nat) (hj : j < len) (hl : len ≤ 8) :
    byteOf [rd m β b o len] j = m (addr β b (o + j)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [W.byte_bit _ _ _ (by omega), rd_bit]
  have h0 : (8 * j + i) / 8 = j := by omega
  have h1 : (8 * j + i) % 8 = i := by omega
  have h2 : 8 * j + i < 64 := by omega
  have h3 : 8 * j + i < 8 * len := by omega
  simp [h0, h1, h2, h3, hi]

theorem cellIs_exists (β : Nat → W) (rs : List Region) (m : Mem) (b k : Nat) : ∃ w, CellIs β rs m b k w :=
  ⟨rd m β b (8 * k) 8, fun _ _ j hj _ => (byteOf_rd m β b (8 * k) 8 j hj (Nat.le_refl _)).symm⟩

/-- A load inside one cell. -/
theorem rd_one (m : Mem) (β : Nat → W) (b k r len : Nat) (w : W) (h : r + len ≤ 8)
    (hw : ∀ j, r ≤ j → j < r + len → m (addr β b (8 * k + j)) = byteOf [w] j) :
    rd m β b (8 * k + r) len = w.ext (8 * r) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rd_bit, W.ext_bit]
  by_cases hl : i < 8 * len
  · rw [Nat.add_assoc, hw (r + i / 8) (by omega) (by omega), W.byte_bit _ _ _ (by omega)]
    have h1 : 8 * (r + i / 8) + i % 8 = 8 * r + i := by omega
    have h2 : i % 8 < 8 := by omega
    simp [h1, h2]
  · simp [hl]

theorem ext_full (w : W) : w.ext 0 64 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [W.ext_bit]; simp [hi]

/-- A load across two cells. -/
theorem rd_two (m : Mem) (β : Nat → W) (b k r len : Nat) (w v : W) (hr : r < 8) (h : 8 < r + len) (hl : len ≤ 8)
    (hw : ∀ j, r ≤ j → j < 8 → m (addr β b (8 * k + j)) = byteOf [w] j)
    (hv : ∀ j, j < r + len - 8 → m (addr β b (8 * (k + 1) + j)) = byteOf [v] j) :
    rd m β b (8 * k + r) len =
      w.ext (8 * r) (64 - 8 * r) ||| (v.ext 0 (8 * (r + len - 8)) <<< (64 - 8 * r)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rd_bit, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W.ext_bit, W.ext_bit]
  have h2 : i % 8 < 8 := by omega
  by_cases h1 : i < 64 - 8 * r
  · rw [Nat.add_assoc, hw (r + i / 8) (by omega) (by omega), W.byte_bit _ _ _ (by omega)]
    have h3 : 8 * (r + i / 8) + i % 8 = 8 * r + i := by omega
    have h4 : i < 8 * len := by omega
    simp [h1, h2, h3, h4, hi]
  · by_cases h4 : i < 8 * len
    · have e : 8 * k + r + i / 8 = 8 * (k + 1) + (r + i / 8 - 8) := by omega
      rw [e, hv _ (by omega), W.byte_bit _ _ _ (by omega)]
      have h3 : 8 * (r + i / 8 - 8) + i % 8 = i - (64 - 8 * r) := by omega
      have h5 : i - (64 - 8 * r) < 8 * (r + len - 8) := by omega
      have h6 : i - (64 - 8 * r) < 64 := by omega
      simp [h1, h2, h3, h4, h5, h6, hi]
    · have h5 : ¬ i - (64 - 8 * r) < 8 * (r + len - 8) := by omega
      simp [h1, h4, h5]

/-- The cell `old` with its bytes `r .. r+n-1` replaced by the bytes `s .. s+n-1` of `v`. -/
def patch (old v : W) (r n s : Nat) : W :=
  (old.ext 0 (8 * r) ||| (v.ext (8 * s) (8 * n) <<< (8 * r))) |||
    (old.ext (8 * (r + n)) (64 - 8 * (r + n)) <<< (8 * (r + n)))

theorem byte_patch (old v : W) (r n s j : Nat) (h : r + n ≤ 8) (hs : s + n ≤ 8) (hj : j < 8) :
    byteOf [patch old v r n s] j = if r ≤ j ∧ j < r + n then byteOf [v] (s + (j - r)) else byteOf [old] j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [W.byte_bit _ _ _ hj]
  simp only [patch, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W.ext_bit]
  have h0 : 8 * j + i < 64 := by omega
  by_cases h1 : j < r
  · have a1 : ¬ (r ≤ j ∧ j < r + n) := by omega
    have a2 : 8 * j + i < 8 * r := by omega
    have a3 : 8 * j + i < 8 * (r + n) := by omega
    rw [if_neg a1, W.byte_bit _ _ _ hj]
    simp [h0, a2, a3, hi]
  · by_cases h2 : j < r + n
    · have a1 : r ≤ j ∧ j < r + n := by omega
      have a2 : ¬ 8 * j + i < 8 * r := by omega
      have a3 : 8 * j + i < 8 * (r + n) := by omega
      have a4 : 8 * j + i - 8 * r < 8 * n := by omega
      have a5 : 8 * j + i - 8 * r < 64 := by omega
      have a6 : 8 * s + (8 * j + i - 8 * r) = 8 * (s + (j - r)) + i := by omega
      rw [if_pos a1, W.byte_bit _ _ _ (by omega)]
      simp [h0, a2, a3, a4, a5, a6, hi]
    · have a1 : ¬ (r ≤ j ∧ j < r + n) := by omega
      have a2 : ¬ 8 * j + i < 8 * r := by omega
      have a3 : ¬ 8 * j + i < 8 * (r + n) := by omega
      have a4 : ¬ 8 * j + i - 8 * r < 8 * n := by omega
      have a5 : 8 * j + i - 8 * (r + n) < 64 := by omega
      have a6 : 8 * (r + n) + (8 * j + i - 8 * (r + n)) = 8 * j + i := by omega
      have a7 : 8 * j + i - 8 * (r + n) < 64 - 8 * (r + n) := by omega
      rw [if_neg a1, W.byte_bit _ _ _ hj]
      simp [h0, a2, a3, a4, a5, a6, a7, hi]

/-- What the memory proofs use of a layout. -/
structure Lay (β : Nat → W) (rs : List Region) : Prop where
  nowrap : ∀ r ∈ rs, (β r.base).toNat + r.hi ≤ 2 ^ 64
  sep : ∀ r ∈ rs, ∀ r' ∈ rs, r.w = true → r.base ≠ r'.base →
    (β r.base).toNat + r.hi ≤ (β r'.base).toNat + r'.lo ∨ (β r'.base).toNat + r'.hi ≤ (β r.base).toNat + r.lo

theorem Layout.lay {env : Env} {p : Program} {c : Contract} {β : Nat → W} (h : Layout env p c β) :
    Lay β (c.all p) := ⟨h.nowrap, h.sep⟩

theorem addr_val {β : Nat → W} {b o : Nat} (h : (β b).toNat + o < 2 ^ 64) :
    (addr β b o).toNat = (β b).toNat + o := by
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A byte of a writable region has another address than any other byte of a region. -/
theorem Lay.addr_inj {β : Nat → W} {rs : List Region} (L : Lay β rs) {r r' : Region} {b o b' o' : Nat}
    (hr : r ∈ rs) (hr' : r' ∈ rs) (hw : r.w = true) (h : r.Has b o) (h' : r'.Has b' o')
    (e : addr β b o = addr β b' o') : b = b' ∧ o = o' := by
  obtain ⟨rfl, h1, h2⟩ := h
  obtain ⟨rfl, h3, h4⟩ := h'
  have n1 := L.nowrap r hr
  have n2 := L.nowrap r' hr'
  have e' := congrArg BitVec.toNat e
  rw [addr_val (by omega), addr_val (by omega)] at e'
  by_cases hb : r.base = r'.base
  · rw [hb] at e'; exact ⟨hb, by omega⟩
  · have := L.sep r hr r' hr' hw hb; omega

theorem write_in (m : Mem) (β : Nat → W) (b o size j : Nat) (ws : List W) (hj : j < size) (hs : size ≤ 2 ^ 64) :
    m.write (addr β b o) size ws (addr β b (o + j)) = byteOf ws j := by
  have : (addr β b (o + j) - addr β b o).toNat = j := by
    rw [← addr_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  simp [Mem.write, this, hj]

theorem write_out (m : Mem) (β : Nat → W) (b o size : Nat) (ws : List W) (a : W)
    (h : ∀ j, j < size → a ≠ addr β b (o + j)) : m.write (addr β b o) size ws a = m a := by
  unfold Mem.write
  split
  · rename_i hlt
    exfalso
    apply h _ hlt
    rw [← addr_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · rfl

end Isa
