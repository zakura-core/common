import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Upper-limb Pallas challenges

This models the sampler after it receives a uniform 128-bit string. It checks the
Montgomery representation and the root bound for a uniform challenge. The final
two lemmas account for independent choices and composition by counting. Applying
those lemmas to Hinoki requires a separate bound for its adaptive Fiat–Shamir
transcript, including the nonce work and the rest of the proof.

Run `lean -DwarningAsError=true PallasChallenge.lean` with built mathlib dependencies
on `LEAN_PATH`. Checked with Lean 4.30.0 and mathlib at c5ea00351c28e24afc9f0f84379aa41082b1188f.
-/

namespace Hinoki.PallasChallenge

def challengeCount : ℕ := 2 ^ 126

def montgomeryShift : ℕ := 2 ^ 128

def pallasModulus : ℕ :=
  0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

/-- Drop the first factor of the quotient–remainder decomposition, the top two bits. -/
def maskedSample (raw : Fin (4 * challengeCount)) : Fin challengeCount :=
  (finProdFinEquiv.symm raw).2

theorem maskedSample_eq_mod (raw : Fin (4 * challengeCount)) :
    (maskedSample raw).val = raw.val % challengeCount := rfl

/-- In little-endian limb order, the mask retains all of `lo` and 62 bits of `hi`. -/
theorem maskedSample_little_endian (lo hi : Fin (2 ^ 64)) :
    (maskedSample (finProdFinEquiv (hi, lo) : Fin (2 ^ 64 * 2 ^ 64))).val =
      lo.val + 2 ^ 64 * (hi.val % 2 ^ 62) := by
  rw [maskedSample_eq_mod]
  change (lo.val + 2 ^ 64 * hi.val) % (2 ^ 64 * 2 ^ 62) = _
  have split : lo.val + 2 ^ 64 * hi.val =
      (lo.val + 2 ^ 64 * (hi.val % 2 ^ 62)) + (2 ^ 64 * 2 ^ 62) * (hi.val / 2 ^ 62) := by
    conv_lhs => rw [← Nat.mod_add_div hi.val (2 ^ 62)]
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  let retained : Fin (2 ^ 62) := ⟨hi.val % 2 ^ 62, Nat.mod_lt _ (by decide)⟩
  exact (finProdFinEquiv (retained, lo)).isLt

/-- Every retained value has exactly four preimages under the mask. -/
theorem maskedSample_fiber_card (sample : Fin challengeCount) :
    Fintype.card {raw : Fin (4 * challengeCount) // maskedSample raw = sample} = 4 := by
  let e : Fin 4 × Fin challengeCount ≃ Fin (4 * challengeCount) := finProdFinEquiv
  let fiber : {raw : Fin (4 * challengeCount) // maskedSample raw = sample} ≃ Fin 4 :=
    { toFun := fun raw => (e.symm raw.val).1
      invFun := fun high => ⟨e (high, sample), by
        change (e.symm (e (high, sample))).2 = sample
        rw [e.symm_apply_apply]⟩
      left_inv := fun raw => Subtype.ext (by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Prod.ext rfl raw.property.symm)
      right_inv := fun high => by simp }
  simpa using Fintype.card_congr fiber

/-- The two zero low limbs make the raw Montgomery residue a multiple of 2^128. -/
def montgomeryRepr (sample : Fin challengeCount) : Fin pallasModulus :=
  ⟨sample.val * montgomeryShift, by
    calc
      sample.val * montgomeryShift < challengeCount * montgomeryShift :=
        Nat.mul_lt_mul_of_pos_right sample.isLt (by decide)
      _ < pallasModulus := by decide⟩

theorem montgomeryRepr_injective : Function.Injective montgomeryRepr := by
  intro a b h
  apply Fin.ext
  have heq := congrArg Fin.val h
  change a.val * montgomeryShift = b.val * montgomeryShift at heq
  exact Nat.eq_of_mul_eq_mul_right (by decide) heq

/-- At most the degree many retained samples are roots of a fixed nonzero polynomial. -/
theorem root_sample_bound {K : Type*} [Field K] [DecidableEq K]
    (sample : Fin challengeCount → K) (injective : Function.Injective sample)
    (p : Polynomial K) (hp : p ≠ 0) :
    (Finset.univ.filter fun i => p.eval (sample i) = 0).card ≤ p.natDegree := by
  classical
  calc
    _ ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn sample _ injective.injOn
      intro i hi
      have root := (Finset.mem_filter.mp hi).2
      simpa [Polynomial.mem_roots hp, Polynomial.IsRoot] using root
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _

/-- Independent finite choices use a Cartesian product for the joint event. -/
theorem independent_count {A B : Type*} (acceptedWork : Finset A) (acceptedChallenges : Finset B)
    (maxWork maxChallenges : ℕ) (workBound : acceptedWork.card ≤ maxWork)
    (challengeBound : acceptedChallenges.card ≤ maxChallenges) :
    (acceptedWork ×ˢ acceptedChallenges).card ≤ maxWork * maxChallenges := by
  rw [Finset.card_product]
  exact Nat.mul_le_mul workBound challengeBound

/-- Compose event bounds over a common sample space. This step needs no independence. -/
theorem composed_count {Ω : Type*} [DecidableEq Ω] {rounds : ℕ}
    (events : Fin rounds → Finset Ω) (bounds : Fin rounds → ℕ)
    (perRound : ∀ i, (events i).card ≤ bounds i) :
    (Finset.univ.biUnion events).card ≤ ∑ i, bounds i := by
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => perRound i)

/-- Tapes that hit a forbidden challenge. Each next forbidden set can depend
on the complete preceding history, newest challenge first. -/
def badTapes {C : Type*} [Fintype C] [DecidableEq C] (forbidden : List C → Finset C) :
    (n : ℕ) → List C → Finset (Fin n → C)
  | 0, _ => ∅
  | n + 1, history =>
    let now := forbidden history ×ˢ (Finset.univ : Finset (Fin n → C))
    let later := Finset.univ.biUnion fun c =>
      ({c} : Finset C) ×ˢ badTapes forbidden n (c :: history)
    (now ∪ later).map (Fin.consEquiv fun _ => C).toEmbedding

/-- With a uniform independent challenge at each round, the fraction of tapes
that hit a forbidden value is at most `n * degree / Fintype.card C`. The bound
allows each forbidden set to depend on the preceding challenges. -/
theorem adaptive_count {C : Type*} [Fintype C] [DecidableEq C]
    (forbidden : List C → Finset C) (degree : ℕ)
    (perHistory : ∀ history, (forbidden history).card ≤ degree) (n : ℕ) (history : List C) :
    (badTapes forbidden n history).card * Fintype.card C ≤ n * degree * (Fintype.card C) ^ n := by
  induction n generalizing history with
  | zero => simp [badTapes]
  | succ n ih =>
    let width := Fintype.card C
    let now := forbidden history ×ˢ (Finset.univ : Finset (Fin n → C))
    let suffix c := ({c} : Finset C) ×ˢ badTapes forbidden n (c :: history)
    let later := Finset.univ.biUnion suffix
    have nowBound : now.card * width ≤ degree * width ^ (n + 1) := by
      have cardNow : now.card = (forbidden history).card * width ^ n := by
        simp [now, Finset.card_product, width]
      rw [cardNow, pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (perHistory history)
    have laterBound : later.card * width ≤ width * (n * degree * width ^ n) := by
      calc
        later.card * width ≤ (∑ c, (suffix c).card) * width :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ c, (badTapes forbidden n (c :: history)).card * width := by
          simp [suffix, Finset.sum_mul]
        _ ≤ ∑ _ : C, n * degree * width ^ n :=
          Finset.sum_le_sum fun c _ => ih (c :: history)
        _ = _ := by simp [width]
    calc
      _ ≤ (now.card + later.card) * width := by
        rw [badTapes, Finset.card_map]
        exact Nat.mul_le_mul_right _ (Finset.card_union_le now later)
      _ ≤ degree * width ^ (n + 1) + width * (n * degree * width ^ n) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add nowBound laterBound
      _ = _ := by
        change _ = (n + 1) * degree * width ^ (n + 1)
        rw [pow_succ]
        ring

/-- Instantiate the adaptive tape bound with the roots of each round's
nonzero residual polynomial. The residual may depend on the earlier tape. -/
theorem interactive_polynomial_count {K : Type*} [Field K] [DecidableEq K]
    (sample : Fin challengeCount → K) (injective : Function.Injective sample)
    (residual : List (Fin challengeCount) → Polynomial K) (d n : ℕ)
    (nonzero : ∀ history, residual history ≠ 0)
    (degreeBound : ∀ history, (residual history).natDegree ≤ d) :
    let roots := fun history => Finset.univ.filter fun i => (residual history).eval (sample i) = 0
    (badTapes roots n []).card * challengeCount ≤ n * d * challengeCount ^ n := by
  dsimp only
  simpa only [Fintype.card_fin] using
    adaptive_count _ d (fun history =>
      (root_sample_bound sample injective _ (nonzero history)).trans (degreeBound history)) n []

#print axioms maskedSample_little_endian
#print axioms maskedSample_fiber_card
#print axioms montgomeryRepr_injective
#print axioms root_sample_bound
#print axioms independent_count
#print axioms composed_count
#print axioms adaptive_count
#print axioms interactive_polynomial_count

end Hinoki.PallasChallenge
