import SecondTreeRankGrowth
import Mathlib.Data.BitVec

/-!
# Finite leading-ratio checks in the binary word model

The table uses the same low-bit-first reduction polynomial as the scalar
field representation. The bridge to a field is explicit in WordModel.
-/

namespace Hinoki.SecondTreeHiding.BinaryRatios

open Polynomial Finset LinearMap Module

abbrev Word := BitVec 128

/-- Carryless multiplication with the reduction word for
`X^128 + X^7 + X^2 + X + 1`. Bit zero is the constant coefficient. -/
def wordMul (a b : Word) : Word :=
  ((List.range 128).foldl (fun (pair : Word × Word) i =>
    let (v, acc) := pair
    let next := (v <<< 1) ^^^ (if v.getLsbD 127 then (0x87 : Word) else 0)
    (next, if b.getLsbD i then acc ^^^ v else acc)) (a, 0)).2

private def normalizers : ℕ → List Word
  | 0 => []
  | n + 1 =>
    let previous := normalizers n
    previous ++ [previous.foldl (fun v a => wordMul v (v ^^^ a)) ((1 : Word) <<< n)]

private def table : List Word :=
  [0x1,
   0x6,
   0x168,
   0x1166880,
   0x10116166868808000,
   0x1161668166868806880808780878c62,
   0xe4e99706977dcfa5977dcfdeca5763a3,
   0xd738e365b46abbf3b9db1ae235f97b78,
   0xdb3f8356fe4c8aae030f75909af71f18,
   0xd8e6a10ef60e47347206f70a338f4695,
   0x8ee9519cd23466ce51dd7adac28a6297]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem normalizerTable : normalizers 11 = table := by decide +kernel

private def atIndex (i : ℕ) : Word := table[i]?.getD 0

private def prefixProd (offset n : ℕ) : Word :=
  ((List.range n).map (fun i => atIndex (offset + i))).foldl wordMul 1

private def carryLeft (k r : ℕ) : Word :=
  wordMul (atIndex k) (wordMul (atIndex r) (prefixProd k r))

private def carryRight (k r : ℕ) : Word :=
  wordMul (atIndex 0) (wordMul (prefixProd 0 r) (atIndex (k + r)))

private def carryCheck (k r : ℕ) : Bool :=
  decide (carryLeft k r ≠ carryRight k r)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem carryTable :
    ((List.range 4).all fun k => (List.range 6).all fun r => carryCheck (k + 1) (r + 1))
      = true := by
  decide +kernel

/-- A field interpretation of the exact two word operations used by the
table. This is a premise for transferring the finite calculation. -/
structure WordModel (K : Type*) [Field K] where
  read : Word → K
  injective : Function.Injective read
  zero : read 0 = 0
  one : read 1 = 1
  xor (a b : Word) : read (a ^^^ b) = read a + read b
  mul (a b : Word) : read (wordMul a b) = read a * read b

variable {K : Type*} [Field K]

private theorem subspaceEvalFold (x : ℕ → K) (n : ℕ) (t : K) :
    (subspacePoly x n).eval t =
      (List.range n).foldl (fun v a => v * (v + normalizer x a)) t := by
  induction n with
  | zero => simp [subspacePoly]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ← ih]
    simp only [List.foldl_cons, List.foldl_nil, subspacePoly, eval_mul, eval_add, eval_C,
      normalizer]

private theorem mapFold (model : WordModel K) (values : List Word) (initial : Word) :
    model.read (values.foldl (fun v a => wordMul v (v ^^^ a)) initial) =
      (values.map model.read).foldl (fun v a => v * (v + a)) (model.read initial) := by
  induction values generalizing initial with
  | nil => rfl
  | cons a values ih =>
    simp only [List.map_cons, List.foldl_cons, ih, model.mul, model.xor]

private theorem normalizersRead (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i) (n : ℕ) (cap : n ≤ 11) :
    (normalizers n).map model.read = (List.range n).map (normalizer x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlier := ih (Nat.le_of_succ_le cap)
    rw [normalizers, List.range_succ, List.map_append, List.map_append, earlier]
    simp only [List.map_cons, List.map_nil, mapFold, earlier, basis n cap]
    congr 2
    rw [List.foldl_map]
    exact (subspaceEvalFold x n (x n)).symm

private theorem atIndexRead (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i) (i : ℕ) (hi : i < 11) :
    model.read (atIndex i) = normalizer x i := by
  have agree := congrArg (fun list : List K => list[i]?) (normalizersRead model x basis 11 le_rfl)
  change ((normalizers 11).map model.read)[i]? =
    ((List.range 11).map (normalizer x))[i]? at agree
  rw [normalizerTable, List.getElem?_map, List.getElem?_map, List.getElem?_range hi] at agree
  have present : i < table.length := by simpa [table] using hi
  simpa only [atIndex, List.getElem?_eq_getElem present, Option.map_some, Option.getD_some,
    Option.some.injEq] using agree

private theorem prefixProdRead (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i) (offset n : ℕ)
    (room : offset + n ≤ 11) :
    model.read (prefixProd offset n) = ∏ i ∈ range n, normalizer x (offset + i) := by
  induction n with
  | zero => exact model.one
  | succ n ih =>
    rw [prefixProd, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, model.mul]
    change model.read (prefixProd offset n) * model.read (atIndex (offset + n)) = _
    rw [ih (by omega), atIndexRead model x basis (offset + n) (by omega), Finset.prod_range_succ]

/-- The odd carry cases have a different coefficient ratio from the
even case, expressed without field division. There are four offsets and
six possible nonempty carries below index 87. -/
theorem oddCarryCross (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i)
    (k r : ℕ) (kMin : 1 ≤ k) (kMax : k ≤ 4) (rMin : 1 ≤ r) (rMax : r ≤ 6) :
    normalizer x k * (normalizer x r * ∏ i ∈ range r, normalizer x (k + i)) ≠
      normalizer x 0 * ((∏ i ∈ range r, normalizer x i) * normalizer x (k + r)) := by
  have all := List.all_eq_true.mp carryTable
  have inner := all (k - 1) (List.mem_range.mpr (by omega))
  have checked := List.all_eq_true.mp inner (r - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel kMin, Nat.sub_add_cancel rMin] at checked
  have wordNe : carryLeft k r ≠ carryRight k r := of_decide_eq_true checked
  have fieldNe := model.injective.ne wordNe
  simpa only [carryLeft, carryRight, model.mul,
    atIndexRead model x basis k (by omega), atIndexRead model x basis r (by omega),
    atIndexRead model x basis 0 (by decide), atIndexRead model x basis (k + r) (by omega),
    prefixProdRead model x basis k r (by omega),
    prefixProdRead model x basis 0 r (by omega), Nat.zero_add] using fieldNe

private theorem tableNonzero (i : ℕ) (hi : i < 11) : atIndex i ≠ 0 := by
  have checked : table.all (fun w => decide (w ≠ 0)) = true := by decide +kernel
  have h : i < table.length := by simpa [table] using hi
  have member : table[i]'h ∈ table := List.getElem_mem h
  refine of_decide_eq_true ?_
  simpa only [atIndex, List.getElem?_eq_getElem h, Option.getD_some] using
    List.all_eq_true.mp checked _ member

theorem modelNormalizerNonzero (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i) (i : ℕ) (hi : i < 11) :
    normalizer x i ≠ 0 := by
  rw [← atIndexRead model x basis i hi, ← model.zero]
  exact model.injective.ne (tableNonzero i hi)

private theorem modelNormalizerZeroIndex (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i) : normalizer x 0 = 1 := by
  have atOne : model.read (1 : Word) = x 0 := basis 0 (by decide)
  have first : x 0 = 1 := atOne.symm.trans model.one
  simp [normalizer, subspacePoly, first]

/-- Below the paired-column limit, the even indices have the common
leading ratio and the odd ones have a different ratio. -/
theorem binaryPairedRatio (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i)
    (k j : ℕ) (kMin : 1 ≤ k) (kMax : k ≤ 4) (inPrefix : j < 87) :
    pairedRatio x k 7 j = (normalizer x k)⁻¹ ↔ j % 2 = 0 := by
  have zeroNorm := modelNormalizerZeroIndex model x basis
  have norm (i : ℕ) (hi : i < 11) := modelNormalizerNonzero model x basis i hi
  have width : j + 1 < 2 ^ (7 : ℕ) := by omega
  by_cases even : j % 2 = 0
  · have hq : j / 2 < 2 ^ (6 : ℕ) := by omega
    have index : j = carryIndex 0 (j / 2) - 1 := by simp [carryIndex]; omega
    have ratio := pairedRatioCarry x k 6 0 (j / 2) hq (fun i hi => norm i (by omega))
    rw [← index] at ratio
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, one_mul, Nat.add_zero,
      zeroNorm, one_div] at ratio
    exact iff_of_true ratio even
  · obtain ⟨n, r, q, split, hq, index⟩ := carryDecompose 7 j width
    have rMin : 1 ≤ r := by
      by_contra! h
      have zero : r = 0 := by omega
      rw [zero, carryIndex] at index
      simp only [pow_zero, one_mul, Nat.add_sub_cancel] at index
      omega
    have rMax : r ≤ 6 := by omega
    have ratio := pairedRatioCarry x k n r q hq
      (fun i hi => norm i (by rw [← split] at hi; omega))
    rw [← index, ← split] at ratio
    have pivot : normalizer x (k + r) ≠ 0 := norm (k + r) (by omega)
    have lowProd : (∏ i ∈ range r, normalizer x i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => norm i (by have := Finset.mem_range.mp hi; omega)
    have different := oddCarryCross model x basis k r kMin kMax rMin rMax
    apply iff_of_false
    · intro same
      rw [ratio, ← one_div] at same
      have cross := (div_eq_div_iff (mul_ne_zero lowProd pivot) (norm k (by omega))).mp same
      apply different
      rw [zeroNorm, one_mul, mul_comm (normalizer x k)]
      simpa only [one_mul] using cross
    · exact even

section PairedSample

variable {P V : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
variable [AddCommGroup V] [Module K V]

/-- The binary ratio check discharges the separation premise for a
degree-1407 paired evaluation. The two head conditions identify the
leading index of a nonzero combination in each class. -/
theorem binaryPairedFieldGrowth (model : WordModel K) (x : ℕ → K)
    (basis : ∀ i < 11, model.read ((1 : Word) <<< i) = x i)
    (k : ℕ) (kMin : 1 ≤ k) (kMax : k ≤ 4)
    (old : P →ₗ[K] V) (lo hi : P →ₗ[K] Polynomial K)
    (even odd : Submodule K P)
    (evenRoom : finrank K (range old) < finrank K even)
    (oddRoom : finrank K (range old) < finrank K odd)
    (evenHead : ∀ v ∈ even, v ≠ 0 → ∃ j < 87, j % 2 = 0 ∧ lo v ≠ 0 ∧
      (hi v).leadingCoeff = pairedRatio x k 7 j * (lo v).leadingCoeff)
    (oddHead : ∀ v ∈ odd, v ≠ 0 → ∃ j < 87, j % 2 ≠ 0 ∧ lo v ≠ 0 ∧
      (hi v).leadingCoeff = pairedRatio x k 7 j * (lo v).leadingCoeff)
    (degreeBound : ∀ v, (lo v).natDegree ≤ 1407 ∧ (hi v).natDegree ≤ 1407) :
    ∃ bad : Finset K, bad.card ≤ 2814 ∧
      ∀ z ∉ bad,
        finrank K (range (old.prod (evalPair lo hi z))) = finrank K (range old) + 2 := by
  apply pairedFieldRankGrowth old lo hi even odd (normalizer x k)⁻¹ 1407 evenRoom oddRoom
  · intro v hv nz
    obtain ⟨j, inPrefix, parity, p, ratio⟩ := evenHead v hv nz
    rw [(binaryPairedRatio model x basis k j kMin kMax inPrefix).mpr parity] at ratio
    exact ⟨p, ratio⟩
  · intro v hv nz
    obtain ⟨j, inPrefix, parity, p, ratio⟩ := oddHead v hv nz
    have distinct : pairedRatio x k 7 j ≠ (normalizer x k)⁻¹ :=
      fun eq => parity ((binaryPairedRatio model x basis k j kMin kMax inPrefix).mp eq)
    exact ⟨p, pairedRatio x k 7 j, distinct, ratio⟩
  · exact degreeBound

end PairedSample

#print axioms normalizerTable
#print axioms carryTable
#print axioms oddCarryCross
#print axioms binaryPairedRatio
#print axioms binaryPairedFieldGrowth

end Hinoki.SecondTreeHiding.BinaryRatios
