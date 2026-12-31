import OracleRounds

/-! Count the work gate on uniform, decoded 64-bit words. -/

namespace Dkt26Work

open OracleRounds

/-- The Rust gate counts leading zeroes after decoding the first eight
digest bytes as a little-endian u64. -/
def pass (bits : Nat) (word : BitVec 64) : Bool := decide (bits ≤ word.clz.toNat)

theorem pass_iff (bits : Nat) (limit : bits ≤ 64) (word : BitVec 64) :
    pass bits word = true ↔ word.toNat < 2 ^ (64 - bits) := by
  simp only [pass, decide_eq_true_eq]
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le BitVec.toNat_lt_two_pow_sub_clz
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  · intro h
    by_cases zero : word = 0
    · have clz : word.clz = 64 := BitVec.clz_eq_iff_eq_zero.mpr zero
      simpa [clz] using limit
    · by_cases enough : bits ≤ word.clz.toNat
      · exact enough
      · have below := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64) zero
        have power : 2 ^ (64 - bits) ≤ 2 ^ (64 - 1 - word.clz.toNat) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact ((Nat.not_lt_of_ge (Nat.le_trans power below)) h).elim

private theorem range_lt_count (n k : Nat) (le : k ≤ n) :
    ((List.range n).filter (fun x => decide (x < k))).length = k := by
  induction n generalizing k with
  | zero =>
    have eq : k = 0 := by omega
    simp [eq]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases ok : k ≤ n
    · have h := ih k ok
      simp [h, Nat.not_lt_of_ge ok]
    · have eq : k = n + 1 := by omega
      subst k
      have all : (List.range n).filter (fun x => decide (x < n + 1)) = List.range n :=
        List.filter_eq_self.mpr (fun x hx => by
          simpa only [decide_eq_true_eq] using Nat.lt_succ_of_lt (List.mem_range.mp hx))
      simp [all]

/-- All 64-bit words in increasing numeric order. The count follows from the range length. -/
def words : List (BitVec 64) := (List.range (2 ^ 64)).map (BitVec.ofNat 64)

theorem passCount (bits : Nat) (limit : bits ≤ 64) :
    (words.filter (pass bits)).length = 2 ^ (64 - bits) := by
  simp only [words, List.filter_map, List.length_map]
  rw [List.filter_congr (q := fun x => decide (x < 2 ^ (64 - bits))) (by
    intro x hx
    have inside := List.mem_range.mp hx
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, pass_iff bits limit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt inside, decide_eq_true_eq])]
  apply range_lt_count
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- Exact gate numerator in the uniform product with any unused suffix. -/
theorem workBound {S : Type} (suffix : List S) (bits : Nat) (limit : bits ≤ 64) :
    2 ^ bits * ((pairs words suffix).filter (fun h => pass bits h.1)).length =
      (pairs words suffix).length := by
  have lifts := gateCount words suffix (pass bits) (fun _ => true)
  simp only [Bool.and_true, filterAll, passCount bits limit] at lifts
  rw [lifts, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le limit, pairSize]
  simp [words]

#print axioms pass_iff
#print axioms workBound

end Dkt26Work
