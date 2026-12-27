/-
# HinokiZK.HybridNumbers: arithmetic of the hybrid (level-0 tree unsalted, level-1 tree salted)

Unit-test stand-in profile `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` (N = 2^15): level-0
tree 2^17 rows, 37 opened; level-1 tree 2^16 rows, 28 opened; `|F| = 2^128`; 32-byte salts
(`|Salt| = 2^256`).  This is NOT the geometry of the pinned Recovery circuits (N = 2^16 or 2^17,
38 level-0 queries, 2^18 or 2^19 level-0 rows; `notes/hyb-scope.md`): none of the numbers below is
about them.  References: `notes/hybrid.md`; `notes/target100.md` sections 0, 3, 4;
`notes/t100-lvl0.md` sections 2.1, 6; `notes/t100-indep.md` section 7.

Everything here is hypothesis-free arithmetic on explicit rationals, EXCEPT `tier1_total` and
`tier1_total_2560`, which take the matching tails `p_t` and `Pr[E_D]` as hypotheses: those numbers
come from paper proofs and from an outward-rounded numerical certificate
(`notes/hyb-inherit.md` 6.2: `p 14 ≤ 2^-117.7784`) and are not certified here.

The counts (131,035 hidden level-0 rows all of class H with `d_x ≥ 2`, the degree counts 7,140 /
6,540 / ..., the pad-reserve parameters 1,192) are INPUTS taken from the notes.  No statement in
this file proves anything about Hinoki's matrices.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace HinokiZK
namespace HybridNumbers

open Finset

set_option exponentiation.threshold 20000

/-! ### Sizes -/

/-- Salt bytes, stand-in: the hybrid removes `37 * 32 = 1184` bytes and keeps `28 * 32 = 896` of
the `65 * 32 = 2080`. -/
theorem salt_bytes : 37 * 32 = 1184 ∧ 28 * 32 = 896 ∧ 65 * 32 = 2080 ∧ 2080 - 1184 = 896 := by
  norm_num

/-- Salt bytes, pinned Recovery-ladder profiles (38 and 28 queries): the hybrid removes
`38 * 32 = 1216` bytes and keeps `28 * 32 = 896` of the `66 * 32 = 2112`. -/
theorem salt_bytes_real : 38 * 32 = 1216 ∧ 66 * 32 = 2112 ∧ 2112 - 1216 = 896 := by
  norm_num

/-- Unopened leaves: `2^17 - 37 = 131035` (level 0, unsalted), `2^16 - 28 = 65508` (level 1,
salted), together `196543`. -/
theorem unopened : 2 ^ 17 - 37 = 131035 ∧ 2 ^ 16 - 28 = 65508 ∧ 131035 + 65508 = 196543 := by
  norm_num

/-! ### Tier 2: the per-query coefficient of the hybrid -/

/-- **Unsalted term.**  131,035 hidden level-0 rows with `d_x ≥ 2` over `|F| = 2^128`:
`131035 * |F|^-2 < 2^-239` (in particular `≤ 2^-238`). -/
theorem gamma_level0 :
    (131035 : ℚ) / (2 ^ 128) ^ 2 < 1 / 2 ^ 239 ∧ (131035 : ℚ) / (2 ^ 128) ^ 2 ≤ 1 / 2 ^ 238 := by
  norm_num

/-- **Salted term.**  65,508 hidden level-1 leaves, each salt guessed with probability `2^-256`:
`65508 * 2^-256 < 2^-240`. -/
theorem gamma_salted : (65508 : ℚ) / 2 ^ 256 < 1 / 2 ^ 240 := by norm_num

/-- **Per-query coefficient of the hybrid, position-free hashes:**
`131035 * |F|^-2 + 65508 * 2^-256 = 196543 * 2^-256 < 2^-238`, and more precisely `< 2^-238.4`
(`196543^5 ≤ 2^88`).  It equals the coefficient of the fully salted protocol
(`196543` hidden salts). -/
theorem gamma_hybrid :
    (131035 : ℚ) / (2 ^ 128) ^ 2 + 65508 / 2 ^ 256 = 196543 / 2 ^ 256 ∧
    (196543 : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 ∧
    (196543 : ℕ) ^ 5 ≤ 2 ^ 88 := by
  norm_num

/-- The same in the cleared-denominator shape of `Hybrid.hybrid_leaf_hiding` with
`M0 = |F|^2 = 2^256`, `e0 x = 1` (i.e. `Dmax = dx = 2`), `|Salt| = 2^256`:
`(|Salt| * Σ_x e0 x + n1 * M0) * 2^238 < M0 * |Salt|`. -/
theorem gamma_hybrid_cleared :
    (2 ^ 256 * (131035 * 1) + 65508 * (2 ^ 128) ^ 2) * 2 ^ 238 < (2 ^ 128) ^ 2 * 2 ^ 256 := by
  norm_num

/-- **Per-query coefficient, every leaf hash position-bound** (`Hybrid.hybrid_position_bound` with
`E0 = 1`, `M0 = |F|^2`): `max (E0 * |Salt|) M0 / (M0 * |Salt|) = 2^-256`. -/
theorem gamma_position_bound :
    ((max (1 * 2 ^ 256) ((2 ^ 128) ^ 2) : ℕ) : ℚ) / ((2 ^ 128) ^ 2 * 2 ^ 256) = 1 / 2 ^ 256 := by
  norm_num

/-- **Salt collision term:** `n1^2 / |Salt| = 65508^2 * 2^-256 < 2^-224`. -/
theorem delta_salt : (65508 : ℚ) ^ 2 / 2 ^ 256 < 1 / 2 ^ 224 := by norm_num

/-- **Constant term of the reduction:** `n_S + 65 ≤ 2237 + 65 = 2302` hash evaluations of the
reduction itself, times the per-query coefficient: `2302 * 196543 * 2^-256 < 2^-227`. -/
theorem constant_term : 2237 + 65 = 2302 ∧ (2302 * 196543 : ℚ) / 2 ^ 256 < 1 / 2 ^ 227 := by
  norm_num

/-- With `Q_L ≤ 2^128` leaf-hash queries the whole leaf term
`(Q_L + 2302) * 196543 * 2^-256 + 65508^2 * 2^-256` is below `2^-110`. -/
theorem leaf_term_at_2_128 :
    ((2 ^ 128 + 2302) * 196543 : ℚ) / 2 ^ 256 + (65508 : ℚ) ^ 2 / 2 ^ 256 < 1 / 2 ^ 110 := by
  norm_num

/-! ### Tier 1: the level-0 bad event (Theorem L0+), arithmetic only -/

/-- The challenge-event count of Theorem L0+ at 2,048 pads:
`(N) 14 + (A) 7140 + (B7) 6540 + (C) 39 + (D2) 15 + (D3) 18 + G_5 1 + g' 1 = 13768`;
with `(B7) 6300` from 2,560 pads on: `13528`.  Degree `(B7) = 109 * 60`. -/
theorem challenge_count :
    14 + 7140 + 6540 + 39 + 15 + 18 + 1 + 1 = 13768 ∧
    14 + 7140 + 6300 + 39 + 15 + 18 + 1 + 1 = 13528 ∧ 109 * 60 = 6540 := by
  norm_num

/-- `13768 / (2^128 - 1) < 2^-114.25` (fourth powers: `13768^4 * 2^457 < (2^128 - 1)^4`), and
`13528 / (2^128 - 1) < 2^-114.25` as well. -/
theorem challenge_term :
    13768 ^ 4 * 2 ^ 457 < (2 ^ 128 - 1) ^ 4 ∧ 13528 ^ 4 * 2 ^ 457 < (2 ^ 128 - 1) ^ 4 := by
  norm_num

/-- The inherited event `E_D` (`notes/t100-lvl0.md` 2.1): degree `6 * (4 * 61) + 5 * (2 * 61) = 2074`
per row; union over 131,035 rows, plus `13 * 2^17` and `78` for coincidences of challenge values:
`(131035 * 2074 + 13 * 2^17 + 78) / 2^128 < 2^-99.97`
(hundredth powers: `(...)^100 * 2^9997 < 2^12800`), in particular `< 2^-99`. -/
theorem ED_term :
    6 * (4 * 61) + 5 * (2 * 61) = 2074 ∧
    (131035 * 2074 + 13 * 2 ^ 17 + 78) ^ 100 * 2 ^ 9997 < 2 ^ 12800 ∧
    ((131035 * 2074 + 13 * 2 ^ 17 + 78 : ℕ) : ℚ) / 2 ^ 128 < 1 / 2 ^ 99 := by
  norm_num

/-- `Q_j = 131035 * C(1192, j) / (2^128 - 1)^j`: the union over the 131,035 unopened level-0 rows
of "the row loses `j` units of rank through the scales and the batching scalars" (Theorem L0+ (b)). -/
def Q (j : ℕ) : ℚ := 131035 * (Nat.choose 1192 j : ℚ) / (2 ^ 128 - 1) ^ j

/-- `Q_1 < 2^-100.78` (fiftieth powers: `(131035 * 1192)^50 * 2^5039 < (2^128 - 1)^50`), in
particular `Q_1 ≤ 2^-100`. -/
theorem Q_one :
    (131035 * 1192) ^ 50 * 2 ^ 5039 < (2 ^ 128 - 1) ^ 50 ∧ Q 1 ≤ 1 / 2 ^ 100 := by
  refine ⟨by norm_num, ?_⟩
  unfold Q
  rw [Nat.choose_one_right]
  norm_num

theorem Q_nonneg (j : ℕ) : 0 ≤ Q j := by
  unfold Q
  have : (0 : ℚ) < 2 ^ 128 - 1 := by norm_num
  positivity

/-- `Q_j ≤ Q_2 ≤ 2^-219` for `2 ≤ j`: since `C(1192, j+1) ≤ 1192 * C(1192, j)` and
`1192 < 2^128 - 1`, the sequence is decreasing. -/
theorem Q_le (j : ℕ) (hj : 2 ≤ j) : Q j ≤ 1 / 2 ^ 219 := by
  have hstep : ∀ k, Q (k + 1) ≤ Q k := by
    intro k
    unfold Q
    have hpos : (0 : ℚ) < 2 ^ 128 - 1 := by norm_num
    have hch : (Nat.choose 1192 (k + 1) : ℚ) ≤ 1192 * (Nat.choose 1192 k : ℚ) := by
      have h1 : Nat.choose 1192 (k + 1) * (k + 1) = Nat.choose 1192 k * (1192 - k) :=
        Nat.choose_succ_right_eq 1192 k
      have h2 : Nat.choose 1192 (k + 1) ≤ Nat.choose 1192 k * 1192 := by
        calc Nat.choose 1192 (k + 1) ≤ Nat.choose 1192 (k + 1) * (k + 1) :=
              Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
          _ = Nat.choose 1192 k * (1192 - k) := h1
          _ ≤ Nat.choose 1192 k * 1192 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((Nat.choose 1192 (k + 1) : ℕ) : ℚ) ≤ ((Nat.choose 1192 k * 1192 : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast at h3
      linarith
    rw [div_le_div_iff₀ (pow_pos hpos _) (pow_pos hpos _), pow_succ (2 ^ 128 - 1 : ℚ) k]
    have hc0 : (0 : ℚ) ≤ (Nat.choose 1192 k : ℚ) := Nat.cast_nonneg _
    have hp0 : (0 : ℚ) < (2 ^ 128 - 1) ^ k := pow_pos hpos _
    have h1192 : (1192 : ℚ) ≤ 2 ^ 128 - 1 := by norm_num
    calc 131035 * (Nat.choose 1192 (k + 1) : ℚ) * (2 ^ 128 - 1) ^ k
        ≤ 131035 * (1192 * (Nat.choose 1192 k : ℚ)) * (2 ^ 128 - 1) ^ k := by
          gcongr
      _ ≤ 131035 * ((2 ^ 128 - 1) * (Nat.choose 1192 k : ℚ)) * (2 ^ 128 - 1) ^ k := by
          gcongr
      _ = 131035 * (Nat.choose 1192 k : ℚ) * ((2 ^ 128 - 1) ^ k * (2 ^ 128 - 1)) := by ring
  have h2 : Q 2 ≤ 1 / 2 ^ 219 := by
    unfold Q
    rw [Nat.choose_two_right]
    norm_num
  induction j, hj using Nat.le_induction with
  | base => exact h2
  | succ n _ ih => exact (hstep n).trans ih

/-- `2^-114.13`, `2^-117.7784` as rationals: `0.9138 * 2^-114 ≤ 2^-114.13`
(`0.9138^100 ≤ 2^-13`) and `2^-117.7784 ≤ 0.5832 * 2^-117` (`0.5832^1250 ≥ 2^-973`,
`973 = 0.7784 * 1250`).  The constant was `0.5824` in the first version of this file; that
is below the certified tail (`p14_certified_exceeds_5824`), so `tier1_total` could not be applied
to it. -/
theorem exponent_brackets :
    (9138 : ℕ) ^ 100 * 2 ^ 13 ≤ 10 ^ 400 ∧ (10 : ℕ) ^ 5000 ≤ 5832 ^ 1250 * 2 ^ 973 := by
  norm_num

/-- The logged matching tail `p_14 = 3.5076e-36` (`models/t100/lvl0/mbp_2048.log`) and its
certified upper bound (`models/hyb/inherit/match/cert_2048.log`, printed as `3.508769e-36`, hence
at most `3.508770e-36`) lie above `0.5824 * 2^-117` and below `0.5832 * 2^-117`. -/
theorem p14_certified_exceeds_5824 :
    (5824 : ℚ) / 10000 / 2 ^ 117 < 35076 / 10 ^ 40 ∧
      (3508770 : ℚ) / 10 ^ 42 ≤ 5832 / 10000 / 2 ^ 117 := by
  norm_num

/-- **Theorem L0+ (c), the arithmetic, 2,048 pads.**  Let `p t` be upper bounds for
`Pr[matching deficiency ≥ t]` and `pED` for `Pr[E_D]` (INPUTS, not certified here), with

    0 ≤ p t ≤ 1,   p 14 ≤ 0.5832 * 2^-117  (≥ 2^-117.7784),   p 13 ≤ 2^-108,
    p 11 ≤ 2^-89,  p 10 ≤ 2^-61,           0 ≤ pED ≤ 2^-99.

Then the bound of Theorem L0+,

    13768/(2^128 - 1)
      + (1 + 2^-37) * ( p 14 + Σ_{j=1..14} p (14 - j) * Q j + pED * p 11 + Σ_{j=1..11} p (11 - j) * Q j ),

is below `0.9138 * 2^-114`, which is at most `2^-114.13` (`exponent_brackets`), hence below
`2^-100`.  The values in the notes are `p 14 ≤ 2^-117.7784` (certificate), `p 13 = 2^-108.20`, `p 11 = 2^-89.32`,
`p 10 ≤ p 8 = 2^-61.92`, `pED = 2^-99.97`. -/
theorem tier1_total (p : ℕ → ℚ) (pED : ℚ)
    (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (h14 : p 14 ≤ 5832 / 10000 / 2 ^ 117) (h13 : p 13 ≤ 1 / 2 ^ 108)
    (h11 : p 11 ≤ 1 / 2 ^ 89) (h10 : p 10 ≤ 1 / 2 ^ 61)
    (_hED0 : 0 ≤ pED) (hED : pED ≤ 1 / 2 ^ 99) :
    (13768 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
            + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
      < 9138 / 10000 / 2 ^ 114 ∧
    (9138 : ℚ) / 10000 / 2 ^ 114 < 1 / 2 ^ 100 := by
  refine ⟨?_, by norm_num⟩
  have hQ1 := Q_one.2
  have hQ1' := Q_nonneg 1
  have tail : ∀ (m b : ℕ), ∑ j ∈ Ico 2 b, p (m - j) * Q j ≤ (b - 2 : ℕ) * (1 / 2 ^ 219 : ℚ) := by
    intro m b
    calc ∑ j ∈ Ico 2 b, p (m - j) * Q j ≤ ∑ _j ∈ Ico 2 b, (1 / 2 ^ 219 : ℚ) := by
          refine sum_le_sum (fun j hj => ?_)
          have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
          calc p (m - j) * Q j ≤ 1 * Q j :=
                mul_le_mul_of_nonneg_right (hp1 _) (Q_nonneg j)
            _ = Q j := one_mul _
            _ ≤ 1 / 2 ^ 219 := Q_le j hj2
      _ = (b - 2 : ℕ) * (1 / 2 ^ 219 : ℚ) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have s1 : ∑ j ∈ Ico 1 15, p (14 - j) * Q j ≤ 1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219 := by
    rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 15)]
    have t := tail 14 15
    have h : p (14 - 1) * Q 1 ≤ 1 / 2 ^ 108 * (1 / 2 ^ 100) :=
      mul_le_mul h13 hQ1 hQ1' (by norm_num)
    norm_num at t ⊢
    linarith
  have s2 : ∑ j ∈ Ico 1 12, p (11 - j) * Q j ≤ 1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219 := by
    rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 12)]
    have t := tail 11 12
    have h : p (11 - 1) * Q 1 ≤ 1 / 2 ^ 61 * (1 / 2 ^ 100) :=
      mul_le_mul h10 hQ1 hQ1' (by norm_num)
    norm_num at t ⊢
    linarith
  have s3 : pED * p 11 ≤ 1 / 2 ^ 99 * (1 / 2 ^ 89) := mul_le_mul hED h11 (hp0 11) (by norm_num)
  have hsum : p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j + pED * p 11
        + ∑ j ∈ Ico 1 12, p (11 - j) * Q j
      ≤ 5832 / 10000 / 2 ^ 117 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 / 2 ^ 99 * (1 / 2 ^ 89) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219) := by
    linarith
  calc (13768 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
            + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
      ≤ (13768 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (5832 / 10000 / 2 ^ 117 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 / 2 ^ 99 * (1 / 2 ^ 89) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219)) := by
        gcongr
    _ < 9138 / 10000 / 2 ^ 114 := by norm_num

/-- **Theorem L0+ (c), the arithmetic, 2,560 pads and more** (challenge count 13,528; no bound on
`E_D` is needed: `pED ≤ 1`).  With `p 14 ≤ 2^-190`, `p 13 ≤ 2^-108`, `p 11 ≤ 2^-146`,
`p 10 ≤ 2^-61` the bound is below `2^-114.25 + 2^-140`, in particular below `2^-114`. -/
theorem tier1_total_2560 (p : ℕ → ℚ) (pED : ℚ)
    (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (h14 : p 14 ≤ 1 / 2 ^ 190) (h13 : p 13 ≤ 1 / 2 ^ 108)
    (h11 : p 11 ≤ 1 / 2 ^ 146) (h10 : p 10 ≤ 1 / 2 ^ 61)
    (_hED0 : 0 ≤ pED) (hED : pED ≤ 1) :
    (13528 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
            + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
      < 13528 / (2 ^ 128 - 1) + 1 / 2 ^ 140 ∧
    (13528 : ℚ) / (2 ^ 128 - 1) + 1 / 2 ^ 140 < 1 / 2 ^ 114 := by
  refine ⟨?_, by norm_num⟩
  have hQ1 := Q_one.2
  have hQ1' := Q_nonneg 1
  have tail : ∀ (m b : ℕ), ∑ j ∈ Ico 2 b, p (m - j) * Q j ≤ (b - 2 : ℕ) * (1 / 2 ^ 219 : ℚ) := by
    intro m b
    calc ∑ j ∈ Ico 2 b, p (m - j) * Q j ≤ ∑ _j ∈ Ico 2 b, (1 / 2 ^ 219 : ℚ) := by
          refine sum_le_sum (fun j hj => ?_)
          have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
          calc p (m - j) * Q j ≤ 1 * Q j :=
                mul_le_mul_of_nonneg_right (hp1 _) (Q_nonneg j)
            _ = Q j := one_mul _
            _ ≤ 1 / 2 ^ 219 := Q_le j hj2
      _ = (b - 2 : ℕ) * (1 / 2 ^ 219 : ℚ) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have s1 : ∑ j ∈ Ico 1 15, p (14 - j) * Q j ≤ 1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219 := by
    rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 15)]
    have t := tail 14 15
    have h : p (14 - 1) * Q 1 ≤ 1 / 2 ^ 108 * (1 / 2 ^ 100) :=
      mul_le_mul h13 hQ1 hQ1' (by norm_num)
    norm_num at t ⊢
    linarith
  have s2 : ∑ j ∈ Ico 1 12, p (11 - j) * Q j ≤ 1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219 := by
    rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 12)]
    have t := tail 11 12
    have h : p (11 - 1) * Q 1 ≤ 1 / 2 ^ 61 * (1 / 2 ^ 100) :=
      mul_le_mul h10 hQ1 hQ1' (by norm_num)
    norm_num at t ⊢
    linarith
  have s3 : pED * p 11 ≤ 1 * (1 / 2 ^ 146) := mul_le_mul hED h11 (hp0 11) (by norm_num)
  have hsum : p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j + pED * p 11
        + ∑ j ∈ Ico 1 12, p (11 - j) * Q j
      ≤ 1 / 2 ^ 190 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 * (1 / 2 ^ 146) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219) := by
    linarith
  have hmul : (1 + 1 / 2 ^ 37 : ℚ) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
            + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
      ≤ (1 + 1 / 2 ^ 37) * (1 / 2 ^ 190 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 * (1 / 2 ^ 146) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219)) := by
    gcongr
  have hnum : (1 + 1 / 2 ^ 37 : ℚ) * (1 / 2 ^ 190 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 * (1 / 2 ^ 146) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219)) < 1 / 2 ^ 140 := by
    norm_num
  linarith

/-! ### The hybrid's two tiers, numerically -/

/-- **Tier 1 + tier 2 of the hybrid at `Q_L ≤ 2^100` leaf-hash queries** (pure arithmetic): with the
tier-1 bound `0.9138 * 2^-114` of `tier1_total` and the leaf term of
`Hybrid.hybrid_leaf_hiding_pr` at `d_x ≥ 2`,

    0.9138 * 2^-114 + (2^100 + 2302) * 196543 * 2^-256 + 65508^2 * 2^-256 < 2^-114.

NOT included: `delta_0 = Pr[two hidden level-0 rows equal]` (bounded on paper by `2^-853.6`,
`notes/hyb-pair.md` Theorem PF; absent with a position-bound level-0 leaf), `eps_int` (A4),
`eps_fs`, `eps_prg`, `eps_coll`.  Stand-in profile only. -/
theorem hybrid_total_at_2_100 :
    (9138 : ℚ) / 10000 / 2 ^ 114 + ((2 ^ 100 + 2302) * 196543 : ℚ) / 2 ^ 256
        + (65508 : ℚ) ^ 2 / 2 ^ 256 < 1 / 2 ^ 114 := by
  norm_num

end HybridNumbers
end HinokiZK

#print axioms HinokiZK.HybridNumbers.gamma_hybrid
#print axioms HinokiZK.HybridNumbers.challenge_term
#print axioms HinokiZK.HybridNumbers.ED_term
#print axioms HinokiZK.HybridNumbers.Q_le
#print axioms HinokiZK.HybridNumbers.tier1_total
#print axioms HinokiZK.HybridNumbers.p14_certified_exceeds_5824
#print axioms HinokiZK.HybridNumbers.exponent_brackets
#print axioms HinokiZK.HybridNumbers.tier1_total_2560
#print axioms HinokiZK.HybridNumbers.hybrid_total_at_2_100
