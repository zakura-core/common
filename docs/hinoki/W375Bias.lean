/- Compare independent UInt64 choices with independent uniform residues.
   Check after W375Sampling. The mixer average itself uses raw words. -/
import W375Sampling
namespace Layer.RandomMixer
open Coverage

def pool (i : Data) := 2040 - i.1.val

-- Cross-multiply the probability of a residue pattern by the product
-- of pool sizes. preimageLaw counts the words for each legal residue.
def weight (xs : List Data) (j : Data → Nat) :=
  (xs.map fun i => multiplicity (pool i) (j i) * pool i).prod

theorem cell (i : Data) (j : Nat) :
    multiplicity (pool i) j * pool i ≤ 2^64 + 2040 := by
  have h := Nat.mod_add_div (2^64) (pool i)
  have b : pool i ≤ 2040 := Nat.sub_le _ _
  rw [Nat.mul_comm]
  unfold multiplicity
  rw [Nat.mul_add]
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem productBound (xs : List Data) (j : Data → Nat) (short : xs.length ≤ 63488) :
    2^64 * weight xs j ≤ (2^64 + xs.length * 2041) * (2^64)^xs.length := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih =>
    rw [List.length_cons] at short ⊢
    have step : (2^64 + xs.length * 2041) * (2^64 + 2040) ≤
        (2^64 + (xs.length+1) * 2041) * 2^64 := by omega
    rw [show weight (i::xs) j = multiplicity (pool i) (j i) * pool i * weight xs j
          from List.prod_cons, Nat.pow_succ (2^64) xs.length]
    calc
      _ = (2^64 * weight xs j) * (multiplicity (pool i) (j i) * pool i) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (ih (by omega)) (cell i (j i))
      _ = ((2^64 + xs.length * 2041) * (2^64 + 2040)) * (2^64)^xs.length := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ step
      _ = _ := by ac_rfl

theorem relative (xs : List Data) (j : Data → Nat) (short : xs.length ≤ 63488) :
    2^37 * weight xs j ≤ (2^37+1) * (2^64)^xs.length := by
  have step : 2^37 * (2^64 + xs.length * 2041) ≤ 2^64 * (2^37+1) := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^64)
  rw [Nat.mul_left_comm]
  have h := Nat.mul_le_mul_left (2^37) (productBound xs j short)
  rw [← Nat.mul_assoc (2^37) (2^64 + xs.length * 2041)] at h
  rw [← Nat.mul_assoc (2^64) (2^37+1)]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ step)

-- Sum over any event specified by a list of legal residue patterns.
theorem eventBound (xs : List Data) (patterns : List (Data → Nat)) (short : xs.length ≤ 63488) :
    2^37 * (patterns.map (weight xs)).sum ≤
      (2^37+1) * (patterns.length * (2^64)^xs.length) := by
  induction patterns with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length,Nat.mul_add,Nat.mul_add,
      Nat.add_comm]
    exact Nat.add_le_add ih (relative xs j short)

#print axioms eventBound
end Layer.RandomMixer
