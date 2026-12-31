import SecondTreeCertificate

/-!
# Dense BEEP clear observations at a fixed tape

The tape fixes all scalar weights, challenge points and query positions.
These coordinates describe the remaining witness-dependent BEEP field
elements for the wide fixed layout. A Rust trace must separately be shown
to supply this tape and these observations.
-/

namespace Hinoki.SecondTreeHiding

open Polynomial LinearMap Module

structure ClearTape (K : Type*) where
  packedLog : ℕ
  firstRate : ℕ
  initialWeight : ℕ → K
  initialScale : K
  initialPins : List (K × K)
  foldPoint : Fin 8 → K
  deepScale : Fin 8 → K
  deepPoints : Fin 8 → List (K × K)
  switchScale : K
  switchPins : List (K × K)
  firstQueries : List (ℕ × K)

namespace ClearTape

variable {K : Type*} [Field K]

/-- Points and batching scalars are fixed before evaluating a linear view. -/
def challenge (tape : ClearTape K) (round : ℕ) : K :=
  if h : round < 8 then tape.foldPoint ⟨round, h⟩ else 0

private theorem challengeFin (tape : ClearTape K) (i : Fin 8) :
    tape.challenge i.val = tape.foldPoint i := by
  simp only [challenge, dif_pos i.isLt, Fin.eta]

private noncomputable def regularRow (basis : ℕ → K) (log : ℕ) (point : K) (b : ℕ) : K :=
  (novel basis log b).eval point

private noncomputable def interleavedWeights (basis : ℕ → K) (log lanesLog : ℕ)
    (point : K) (word : ℕ) : K :=
  let width := 2 ^ lanesLog
  regularRow basis (log - lanesLog) (point ^ width) (word / width) * point ^ (word % width)

private noncomputable def deepWeights (basis : ℕ → K) (tape : ClearTape K)
    (round : Fin 8) (point : K) : ℕ → K :=
  let log := tape.packedLog - (round.val + 1)
  if round.val = 0 then interleavedWeights basis log 3 point
  else regularRow basis log point

private def batchRows {A : Type*} (previous : K) (points : List (A × K)) (row : A → K) : K :=
  previous + ∑ j : Fin points.length, (points.get j).2 * row (points.get j).1

/-- Weight vector read by the prover at the next sumcheck round. The switch
batch is applied after the fourth fold and its DEEP batch. -/
noncomputable def denseWeights (basis : ℕ → K) (tape : ClearTape K) : ℕ → ℕ → K
  | 0, word =>
    batchRows (tape.initialScale * tape.initialWeight word) tape.initialPins
      (fun z => interleavedWeights basis tape.packedLog 4 z word)
  | round + 1, word =>
    if h : round < 8 then
      let i : Fin 8 := ⟨round, h⟩
      let folded := bindPair (tape.foldPoint i)
        (denseWeights basis tape round (2 * word)) (denseWeights basis tape round (2 * word + 1))
      let batched := batchRows (tape.deepScale i * folded) (tape.deepPoints i)
        (fun z => deepWeights basis tape i z word)
      if round = 3 then
        let log := tape.packedLog - 4
        let switched := batchRows (tape.switchScale * batched) tape.switchPins
          (fun z => regularRow basis log z word)
        batchRows switched tape.firstQueries (fun position =>
          regularRow basis log (rowOffset basis (log + tape.firstRate) position) word)
      else batched
    else 0

private def readWord (word : ℕ) : (ℕ → K) →ₗ[K] K where
  toFun source := source word
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- One word after the first `depth` adjacent-pair contractions. -/
noncomputable def foldedRead (tape : ClearTape K) (depth group : ℕ) : (ℕ → K) →ₗ[K] K :=
  ∑ j ∈ Finset.range (2 ^ depth),
    equalityWeight tape.challenge depth j • readWord (group * 2 ^ depth + j)

theorem foldedReadEval (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (source : ℕ → K) (depth group : ℕ) :
    tape.foldedRead depth group source = bindLow tape.challenge source depth group := by
  rw [bindLowDot binary]
  simp only [foldedRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, readWord,
    LinearMap.coe_mk, AddHom.coe_mk]

theorem foldedReadNext (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (source : ℕ → K) (depth group : ℕ) :
    tape.foldedRead (depth + 1) group source =
      bindPair (tape.challenge depth) (tape.foldedRead depth (2 * group) source)
        (tape.foldedRead depth (2 * group + 1) source) := by
  simp only [foldedReadEval tape binary, bindLow]

private theorem bindLowSplit (challenge word : ℕ → K) (prefixDepth tail group : ℕ) :
    bindLow challenge word (prefixDepth + tail) group =
      bindLow (fun i => challenge (prefixDepth + i)) (bindLow challenge word prefixDepth)
        tail group := by
  induction tail generalizing group with
  | zero => rfl
  | succ tail ih =>
    rw [Nat.add_succ, bindLow, bindLow, ih, ih]

private noncomputable def dotRead (log : ℕ) (weights : ℕ → K)
    (source : ℕ → (ℕ → K) →ₗ[K] K) : (ℕ → K) →ₗ[K] K :=
  ∑ j ∈ Finset.range (2 ^ log), weights j • source j

/-- The order-independent index set of the remaining field observations.
The two coefficients of each polynomial are constant then quadratic. -/
abbrev FieldSite (tape : ClearTape K) :=
  Fin tape.initialPins.length ⊕ Fin tape.switchPins.length ⊕
    (Fin tape.firstQueries.length × Fin 16) ⊕
    ((i : Fin 8) × Fin (tape.deepPoints i).length × Fin 2) ⊕ (Fin 8 × Bool)

/-- Each site reads the witness vector with weights determined by the tape. -/
noncomputable def clearField (basis : ℕ → K) (tape : ClearTape K) :
    FieldSite tape → (ℕ → K) →ₗ[K] K
  | .inl pin => dotRead tape.packedLog
      (interleavedWeights basis tape.packedLog 4 (tape.initialPins.get pin).1) readWord
  | .inr (.inl pin) => dotRead (tape.packedLog - 4)
      (regularRow basis (tape.packedLog - 4) (tape.switchPins.get pin).1) (tape.foldedRead 4)
  | .inr (.inr (.inl (query, lane))) =>
      let log := tape.packedLog - 4
      let point := rowOffset basis (log + tape.firstRate) (tape.firstQueries.get query).1
      dotRead log (regularRow basis log point)
        (fun b => readWord (16 * b + lane.val))
  | .inr (.inr (.inr (.inl ⟨round, sample, side⟩))) =>
      let z := ((tape.deepPoints round).get sample).1
      dotRead (tape.packedLog - (round.val + 1)) (deepWeights basis tape round z)
        (fun b => tape.foldedRead round.val (2 * b + side.val))
  | .inr (.inr (.inr (.inr (round, quadratic)))) =>
      let log := tape.packedLog - (round.val + 1)
      let weight := denseWeights basis tape round.val
      if quadratic then
        dotRead log (fun b => weight (2 * b + 1) + weight (2 * b))
          (fun b => tape.foldedRead round.val (2 * b + 1) + tape.foldedRead round.val (2 * b))
      else dotRead log (fun b => weight (2 * b)) (fun b => tape.foldedRead round.val (2 * b))

/-- Fold an opened first-tree row as the Rust switch does. This is the
same scalar as evaluating the first-folded message at that leaf index. -/
theorem firstQueryFoldReading (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (source : ℕ → K)
    (q : Fin tape.firstQueries.length) :
    (∑ i : Fin 16, weights16 tape.challenge i *
      clearField basis tape (.inr (.inr (.inl (q, i)))) source) =
      (lanePolynomial basis (tape.packedLog - 4) (fun b => tape.foldedRead 4 b source)).eval
        (rowOffset basis (tape.packedLog - 4 + tape.firstRate) (tape.firstQueries.get q).1) := by
  simp only [clearField, dotRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    readWord, LinearMap.coe_mk, AddHom.coe_mk, lanePolynomial, eval_finsetSum, eval_mul, eval_C,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [foldedReadEval tape binary, bindLowFour binary, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [regularRow, Nat.mul_comm b 16]
  ring

private def maskedPadSource (occupied : ℕ) : PadWords K →ₗ[K] (ℕ → K) :=
  LinearMap.pi fun word => maskedPadWord occupied (word / 16) ⟨word % 16, by omega⟩

/-- At the level switch the clear-field evaluator and the second-tree
encoder use the same coefficient from the first four folds. -/
theorem foldedReadSwitch (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (occupied group : ℕ) (pad : PadWords K) :
    tape.foldedRead 4 group (maskedPadSource occupied pad) =
      foldedPadWord occupied (weights16 tape.challenge) group pad := by
  rw [foldedReadEval tape binary]
  exact foldedPadBind binary occupied tape.challenge pad group

/-- The final coefficients from the dense replay agree with the retained
coefficients of the rank certificate. -/
theorem foldedReadFinal (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (occupied : ℕ) (pad : PadWords K) (b : Fin (2 ^ (tape.packedLog - 8))) :
    tape.foldedRead 8 b.val (maskedPadSource occupied pad) =
      finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
        (weights16 (fun j => tape.challenge (4 + j))) pad b := by
  rw [foldedReadEval tape binary]
  change bindLow tape.challenge (maskedPadSource occupied pad) (4 + 4) b.val = _
  rw [bindLowSplit, bindLowFour binary]
  simp only [finalPadWords, LinearMap.pi_apply, LinearMap.comp_apply, foldLinear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Nat.mul_comm b.val 16]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (weights16 (fun j => tape.challenge (4 + j)) i * ·)
    (foldedPadBind binary occupied tape.challenge pad (16 * b.val + i.val))

/-- The pad projection of the remaining BEEP fields. The final message and
opened second-tree rows are already in `retainedPadView`. -/
noncomputable def remainingPadView (basis : ℕ → K) (tape : ClearTape K) (occupied : ℕ) :
    PadWords K →ₗ[K] (FieldSite tape → K) :=
  (LinearMap.pi (clearField basis tape)).comp (maskedPadSource occupied)

/-- The switch reading as a linear combination of the clear pad fields. -/
theorem firstQueryPadFoldReading (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (occupied : ℕ) (pad : PadWords K)
    (q : Fin tape.firstQueries.length) :
    (∑ i : Fin 16, weights16 tape.challenge i *
      remainingPadView basis tape occupied pad (.inr (.inr (.inl (q, i))))) =
      (lanePolynomial basis (tape.packedLog - 4)
        (fun b => foldedPadWord occupied (weights16 tape.challenge) b pad)).eval
        (rowOffset basis (tape.packedLog - 4 + tape.firstRate) (tape.firstQueries.get q).1) := by
  change (∑ i : Fin 16, weights16 tape.challenge i *
    clearField basis tape (.inr (.inr (.inl (q, i)))) (maskedPadSource occupied pad)) = _
  rw [firstQueryFoldReading basis tape binary]
  simp only [foldedReadSwitch tape binary]

private def deepSite (tape : ClearTape K) (i : Fin 8)
    (j : Fin (tape.deepPoints i).length) (side : Fin 2) : tape.FieldSite :=
  .inr (.inr (.inr (.inl ⟨i, j, side⟩)))

/-- The two terminal DEEP fields at each point are the even and odd
evaluations before the last fold. -/
def terminalSite (tape : ClearTape K) (j : Fin (tape.deepPoints 7).length) (side : Fin 2) :
    tape.FieldSite :=
  tape.deepSite 7 j side

private def sumcheckSite (tape : ClearTape K) (i : Fin 8) (quadratic : Bool) :
    tape.FieldSite :=
  .inr (.inr (.inr (.inr (i, quadratic))))

/-- Interpolating a DEEP pair commutes with folding the message. -/
theorem deepPairEval (basis : ℕ → K) (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (i : Fin 8) (j : Fin (tape.deepPoints i).length) (source : ℕ → K) :
    bindPair (tape.challenge i.val)
        (tape.clearField basis (tape.deepSite i j 0) source)
        (tape.clearField basis (tape.deepSite i j 1) source) =
      dotRead (tape.packedLog - (i.val + 1))
        (deepWeights basis tape i ((tape.deepPoints i).get j).1)
        (tape.foldedRead (i.val + 1)) source := by
  let log := tape.packedLog - (i.val + 1)
  let w := deepWeights basis tape i ((tape.deepPoints i).get j).1
  change bindPair (tape.challenge i.val)
    (dotRead log w (fun b => tape.foldedRead i.val (2 * b + 0)) source)
    (dotRead log w (fun b => tape.foldedRead i.val (2 * b + 1)) source) = _
  rw [bindPairWeighted binary]
  simp only [dotRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [foldedReadNext tape binary, bindPairWeighted binary, Nat.add_zero]
  change (1 - tape.challenge i.val) * (w b * _) + tape.challenge i.val * (w b * _) =
    w b * ((1 - tape.challenge i.val) * _ + tape.challenge i.val * _)
  ring

/-- Interpolating the terminal DEEP pair is exactly evaluating the final
folded message at the sample point. -/
theorem terminalPairEval (basis : ℕ → K) (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (j : Fin (tape.deepPoints 7).length) (source : ℕ → K) :
    bindPair (tape.challenge 7)
        (tape.clearField basis (tape.terminalSite j 0) source)
        (tape.clearField basis (tape.terminalSite j 1) source) =
      dotRead (tape.packedLog - 8) (deepWeights basis tape 7 ((tape.deepPoints 7).get j).1)
        (tape.foldedRead 8) source :=
  deepPairEval basis tape binary 7 j source

/-- The weight/message dot product at the start of a dense BEEP round. -/
noncomputable def denseClaim (basis : ℕ → K) (tape : ClearTape K) (round : ℕ) :
    (ℕ → K) →ₗ[K] K :=
  dotRead (tape.packedLog - round) (tape.denseWeights basis round) (tape.foldedRead round)

private noncomputable def beforeBatch (basis : ℕ → K) (tape : ClearTape K) (i : Fin 8) :
    (ℕ → K) →ₗ[K] K :=
  let w := tape.denseWeights basis i.val
  dotRead (tape.packedLog - (i.val + 1))
    (fun b => bindPair (tape.challenge i.val) (w (2 * b)) (w (2 * b + 1)))
    (tape.foldedRead (i.val + 1))

private theorem pairDot (binary : ∀ a : K, a + a = 0) (x e o u v : K) :
    bindPair x u v * bindPair x e o =
      u * e + x * ((u * e + v * o) + (x + 1) * ((v + u) * (o + e))) := by
  rw [bindPair, bindPair]
  linear_combination -x * binary (v * o)

/-- Regroup a sum over consecutive scalar indices into adjacent pairs. -/
theorem sumRangePairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ b ∈ Finset.range (n * 2), f b) =
      ∑ b ∈ Finset.range n, (f (2 * b) + f (2 * b + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * 2 = (n * 2 + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.mul_comm 2 n, add_assoc]

/-- The dense fold gives the verifier's polynomial update from the
constant, quadratic and entering claim at every round. -/
theorem denseSumcheckStep (basis : ℕ → K) (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (i : Fin 8) (fits : i.val < tape.packedLog) (source : ℕ → K) :
    tape.beforeBatch basis i source =
      tape.clearField basis (tape.sumcheckSite i false) source +
        tape.challenge i.val * (tape.denseClaim basis i.val source +
          (tape.challenge i.val + 1) *
            tape.clearField basis (tape.sumcheckSite i true) source) := by
  have logStep : tape.packedLog - i.val = (tape.packedLog - (i.val + 1)) + 1 := by omega
  have claimPairs :
      tape.denseClaim basis i.val source =
        ∑ b ∈ Finset.range (2 ^ (tape.packedLog - (i.val + 1))),
          (tape.denseWeights basis i.val (2 * b) * tape.foldedRead i.val (2 * b) source +
            tape.denseWeights basis i.val (2 * b + 1) * tape.foldedRead i.val (2 * b + 1) source) :=
    by
      rw [denseClaim]
      simp only [dotRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [logStep, pow_succ, sumRangePairs]
  rw [claimPairs]
  simp only [beforeBatch, sumcheckSite, clearField, Bool.false_eq_true, if_false, if_true, dotRead,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    foldedReadNext tape binary, pairDot binary, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem batchDot {A : Type*} (log : ℕ) (prior : ℕ → K) (scale : K)
    (points : List (A × K)) (row : A → ℕ → K) (words : ℕ → (ℕ → K) →ₗ[K] K)
    (source : ℕ → K) :
    dotRead log (fun w => batchRows (scale * prior w) points (fun p => row p w)) words source =
      scale * dotRead log prior words source +
        ∑ j : Fin points.length, (points.get j).2 *
          dotRead log (row (points.get j).1) words source := by
  simp only [dotRead, batchRows, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

/-- Replay the DEEP batch and, at the switch, the pins and opened-row
batch using the disclosed coordinates. -/
private noncomputable def afterBatch (tape : ClearTape K) (i : Fin 8) (pre : K)
    (view : tape.FieldSite → K) : K :=
  let deep := tape.deepScale i * pre +
    ∑ j : Fin (tape.deepPoints i).length, ((tape.deepPoints i).get j).2 *
      bindPair (tape.challenge i.val) (view (tape.deepSite i j 0)) (view (tape.deepSite i j 1))
  if i.val = 3 then
    (tape.switchScale * deep +
      ∑ j : Fin tape.switchPins.length, (tape.switchPins.get j).2 * view (.inr (.inl j))) +
      ∑ j : Fin tape.firstQueries.length, (tape.firstQueries.get j).2 *
        ∑ a : Fin 16, weights16 tape.challenge a * view (.inr (.inr (.inl (j, a))))
  else deep

/-- The dense weight update and the verifier's clear-field batch agree
at every round, including the first-to-second-tree switch. -/
theorem denseBatchStep (basis : ℕ → K) (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (i : Fin 8) (source : ℕ → K) :
    tape.denseClaim basis (i.val + 1) source =
      tape.afterBatch i (tape.beforeBatch basis i source)
        (fun site => tape.clearField basis site source) := by
  let log := tape.packedLog - (i.val + 1)
  let words := tape.foldedRead (i.val + 1)
  let folded := fun b => bindPair (tape.challenge i.val)
    (tape.denseWeights basis i.val (2 * b)) (tape.denseWeights basis i.val (2 * b + 1))
  let deep := fun b => batchRows (tape.deepScale i * folded b) (tape.deepPoints i)
    (fun z => deepWeights basis tape i z b)
  have deepEq : dotRead log deep words source =
      tape.deepScale i * tape.beforeBatch basis i source +
        ∑ j : Fin (tape.deepPoints i).length, ((tape.deepPoints i).get j).2 *
          bindPair (tape.challenge i.val) (tape.clearField basis (tape.deepSite i j 0) source)
            (tape.clearField basis (tape.deepSite i j 1) source) := by
    change dotRead log (fun b => batchRows (tape.deepScale i * folded b) _
      (fun z => deepWeights basis tape i z b)) words source = _
    rw [batchDot]
    simp only [deepPairEval basis tape binary]
    rfl
  unfold denseClaim afterBatch
  simp only [denseWeights, dif_pos i.isLt, Fin.eta, ← challengeFin tape i]
  change dotRead log (fun b =>
    if i.val = 3 then
      batchRows (batchRows (tape.switchScale * deep b) tape.switchPins
        (fun z => regularRow basis (tape.packedLog - 4) z b)) tape.firstQueries
        (fun q => regularRow basis (tape.packedLog - 4)
          (rowOffset basis (tape.packedLog - 4 + tape.firstRate) q) b)
    else deep b) words source = _
  by_cases atSwitch : i.val = 3
  · have index : i = 3 := Fin.ext atSwitch
    subst i
    simp only [if_pos atSwitch]
    have switchDot :
        dotRead log (fun b => batchRows (tape.switchScale * deep b) tape.switchPins
          (fun z => regularRow basis (tape.packedLog - 4) z b)) words source =
          tape.switchScale * dotRead log deep words source +
            ∑ j : Fin tape.switchPins.length, (tape.switchPins.get j).2 *
              tape.clearField basis (.inr (.inl j)) source := batchDot ..
    have queryDot (j : Fin tape.firstQueries.length) :
        dotRead log (regularRow basis (tape.packedLog - 4)
          (rowOffset basis (tape.packedLog - 4 + tape.firstRate) (tape.firstQueries.get j).1))
          words source =
          ∑ a : Fin 16, weights16 tape.challenge a *
            tape.clearField basis (.inr (.inr (.inl (j, a)))) source := by
      rw [firstQueryFoldReading basis tape binary]
      simp only [log, words, dotRead, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, lanePolynomial, eval_finsetSum, eval_mul, eval_C,
        regularRow]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have unscaled (prior : ℕ → K) :
        dotRead log (fun b => batchRows (prior b) tape.firstQueries
          (fun q => regularRow basis (tape.packedLog - 4)
            (rowOffset basis (tape.packedLog - 4 + tape.firstRate) q) b)) words source =
          dotRead log prior words source +
            ∑ j : Fin tape.firstQueries.length, (tape.firstQueries.get j).2 *
              ∑ a : Fin 16, weights16 tape.challenge a *
                tape.clearField basis (.inr (.inr (.inl (j, a)))) source := by
      simpa only [one_mul, queryDot] using batchDot log prior 1 tape.firstQueries
        (fun q => regularRow basis (tape.packedLog - 4)
          (rowOffset basis (tape.packedLog - 4 + tape.firstRate) q)) words source
    rw [unscaled, switchDot, deepEq]
  · simp only [if_neg atSwitch]
    exact deepEq

private theorem batchClaimDifference (tape : ClearTape K) (i : Fin 8) (pre : K)
    (view : tape.FieldSite → K) :
    tape.afterBatch i pre view =
      ((if i.val = 3 then tape.switchScale else 1) * tape.deepScale i) * pre +
        tape.afterBatch i 0 view := by
  unfold afterBatch
  split_ifs <;> simp only [mul_zero, zero_add, mul_add, mul_assoc, add_assoc, one_mul]

/-- On directions killed by the current fold, the constant and quadratic
have the same joint kernel as the preceding pre-batch claim and the
quadratic whenever the incoming batch offset is fixed. This includes
the product of the DEEP and switch scales at the tree boundary. -/
theorem pulseSumcheckKernel (basis : ℕ → K) (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (prev i : Fin 8) (adjacent : prev.val + 1 = i.val)
    (fits : i.val < tape.packedLog) (source : ℕ → K)
    (foldZero : ∀ b < 2 ^ (tape.packedLog - (i.val + 1)),
      tape.foldedRead (i.val + 1) b source = 0)
    (batchOffset : tape.afterBatch prev 0 (fun site => tape.clearField basis site source) = 0)
    (foldNonzero : tape.challenge i.val ≠ 0)
    (batchNonzero : (if prev.val = 3 then tape.switchScale else 1) * tape.deepScale prev ≠ 0) :
    (tape.clearField basis (tape.sumcheckSite i false) source = 0 ∧
        tape.clearField basis (tape.sumcheckSite i true) source = 0) ↔
      (tape.beforeBatch basis prev source = 0 ∧
        tape.clearField basis (tape.sumcheckSite i true) source = 0) := by
  have preZero : tape.beforeBatch basis i source = 0 := by
    simp only [beforeBatch, dotRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun b hb => mul_eq_zero.mpr
      (Or.inr (foldZero b (Finset.mem_range.mp hb)))
  have entering := denseBatchStep basis tape binary prev source
  rw [adjacent, batchClaimDifference, batchOffset, add_zero] at entering
  have step := denseSumcheckStep basis tape binary i fits source
  rw [preZero, entering] at step
  constructor
  · rintro ⟨constant, quad⟩
    rw [constant, quad, mul_zero, add_zero, zero_add] at step
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp step.symm).resolve_left foldNonzero)).resolve_left
      batchNonzero, quad⟩
  · rintro ⟨prior, quad⟩
    rw [prior, quad, mul_zero, mul_zero, add_zero, mul_zero, add_zero] at step
    exact ⟨step.symm, quad⟩

private abbrev ClaimInput (tape : ClearTape K) := K × (tape.FieldSite → K)

private def readClear (tape : ClearTape K) (site : tape.FieldSite) : tape.ClaimInput →ₗ[K] K :=
  (LinearMap.proj site).comp (LinearMap.snd K K (tape.FieldSite → K))

private noncomputable def replayPre (tape : ClearTape K) (i : Fin 8)
    (entering : tape.ClaimInput →ₗ[K] K) : tape.ClaimInput →ₗ[K] K :=
  let x := tape.challenge i.val
  tape.readClear (tape.sumcheckSite i false) +
    x • (entering + (x + 1) • tape.readClear (tape.sumcheckSite i true))

private noncomputable def replayBatch (tape : ClearTape K) (i : Fin 8)
    (pre : tape.ClaimInput →ₗ[K] K) : tape.ClaimInput →ₗ[K] K :=
  let x := tape.challenge i.val
  let deep := tape.deepScale i • pre +
    ∑ j : Fin (tape.deepPoints i).length, ((tape.deepPoints i).get j).2 •
      ((1 - x) • tape.readClear (tape.deepSite i j 0) +
        x • tape.readClear (tape.deepSite i j 1))
  if i.val = 3 then
    (tape.switchScale • deep +
      ∑ j : Fin tape.switchPins.length,
        (tape.switchPins.get j).2 • tape.readClear (.inr (.inl j))) +
      ∑ j : Fin tape.firstQueries.length, (tape.firstQueries.get j).2 •
        ∑ a : Fin 16, weights16 tape.challenge a • tape.readClear (.inr (.inr (.inl (j, a))))
  else deep

/-- Replay the public claim updates from the statement target and clear
field coordinates in the dense tape. -/
noncomputable def replayClaim (tape : ClearTape K) : ℕ → tape.ClaimInput →ₗ[K] K
  | 0 =>
    tape.initialScale • LinearMap.fst K K (tape.FieldSite → K) +
      ∑ j : Fin tape.initialPins.length, (tape.initialPins.get j).2 • tape.readClear (.inl j)
  | n + 1 =>
    if h : n < 8 then
      tape.replayBatch ⟨n, h⟩ (tape.replayPre ⟨n, h⟩ (tape.replayClaim n))
    else 0

private theorem replayBatchEval (tape : ClearTape K) (binary : ∀ a : K, a + a = 0) (i : Fin 8)
    (pre : tape.ClaimInput →ₗ[K] K) (input : tape.ClaimInput) :
    tape.replayBatch i pre input = tape.afterBatch i (pre input) input.2 := by
  unfold replayBatch afterBatch
  split_ifs <;>
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      readClear, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply,
      bindPairWeighted binary]

private noncomputable def statementTarget (tape : ClearTape K) : (ℕ → K) →ₗ[K] K :=
  dotRead tape.packedLog tape.initialWeight readWord

/-- The dense dot invariant initializes with the statement and initial pin
batch, and holds through all eight rounds. -/
theorem replayClaimDense (basis : ℕ → K) (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (wide : 8 ≤ tape.packedLog) (n : ℕ) (valid : n ≤ 8) (source : ℕ → K) :
    tape.replayClaim n
        (tape.statementTarget source, fun site => tape.clearField basis site source) =
      tape.denseClaim basis n source := by
  induction n with
  | zero =>
    have word (b : ℕ) : tape.foldedRead 0 b = readWord b := by
      ext input
      rw [foldedReadEval tape binary]
      rfl
    simp only [denseClaim, Nat.sub_zero, denseWeights, replayClaim, batchDot, clearField,
      statementTarget, readClear, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.proj_apply]
    rw [funext word]
  | succ n ih =>
    have before : n < 8 := by omega
    let i : Fin 8 := ⟨n, before⟩
    rw [replayClaim, dif_pos before, replayBatchEval tape binary,
      denseBatchStep basis tape binary i]
    congr 1
    rw [denseSumcheckStep basis tape binary i (by dsimp [i]; omega)]
    simp only [replayPre, readClear, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]
    rw [ih (by omega)]

private theorem replayPreDense (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (wide : 8 ≤ tape.packedLog) (i : Fin 8) (source : ℕ → K) :
    tape.replayPre i (tape.replayClaim i.val)
        (tape.statementTarget source, fun site => tape.clearField basis site source) =
      tape.beforeBatch basis i source := by
  simp only [replayPre, readClear, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]
  rw [replayClaimDense basis tape binary wide i.val i.isLt.le,
    denseSumcheckStep basis tape binary i (i.isLt.trans_le wide)]

/-- The initial statement dot product on the original pad coordinates. -/
noncomputable def statementPadTarget (tape : ClearTape K) (occupied : ℕ) :
    PadWords K →ₗ[K] K :=
  tape.statementTarget.comp (maskedPadSource occupied)

private def physicalDataWords (domain occupied : ℕ) : Finset ℕ :=
  (Finset.range domain).filter fun word => 3072 ≤ word ∧ word / 16 < occupied * 16

/-- Measure each data word at its physical address and add its weight at
the corresponding copied-pad home, as in the fixed-mask weight extension. -/
def extendDataWeights (domain occupied : ℕ) (data : ℕ → K) (destination : ℕ) : K :=
  ∑ word ∈ physicalDataWords domain occupied,
    ((if destination = word then data word else 0) +
      (if destination = home (dataGroupCopy (word / 16)) then data word else 0))

/-- Inside the data slice the extension leaves the supplied weight at its
original physical address. -/
theorem extendDataWeightsAtData (domain occupied : ℕ) (data : ℕ → K) (destination : ℕ)
    (capacity : 1216 + (occupied - 88) ≤ 1680)
    (inDomain : destination < domain) (start : 3072 ≤ destination)
    (stop : destination / 16 < occupied * 16) :
    extendDataWeights domain occupied data destination = data destination := by
  have distinct (word : ℕ) (hw : word ∈ physicalDataWords domain occupied) :
      destination ≠ home (dataGroupCopy (word / 16)) := by
    have valid := dataGroupCopyValid occupied (word / 16) capacity (Finset.mem_filter.mp hw).2.2
    have bound := copyHomeBound _ valid
    omega
  have member : destination ∈ physicalDataWords domain occupied :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inDomain, start, stop⟩
  simp only [extendDataWeights, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos member]
  rw [show (∑ word ∈ physicalDataWords domain occupied,
      if destination = home (dataGroupCopy (word / 16)) then data word else 0) = 0 from
    Finset.sum_eq_zero fun w hw => if_neg (distinct w hw), add_zero]

/-- At a copied-pad home the extension stores the sum over the data
positions that use that copy. -/
theorem extendDataWeightsAtHome (domain occupied : ℕ) (data : ℕ → K) (copy : ℕ)
    (valid : copy < 1680) :
    extendDataWeights domain occupied data (home copy) =
      ∑ word ∈ (physicalDataWords domain occupied).filter
        (fun w => copy = dataGroupCopy (w / 16)),
        data word := by
  have distinct (word : ℕ) (hw : word ∈ physicalDataWords domain occupied) :
      home copy ≠ word := by
    have start := (Finset.mem_filter.mp hw).2.1
    have bound := copyHomeBound copy valid
    omega
  simp only [extendDataWeights, Finset.sum_add_distrib, Finset.sum_filter,
    copyHomeInjective.eq_iff]
  rw [show (∑ word ∈ physicalDataWords domain occupied,
      if home copy = word then data word else 0) = 0 from
    Finset.sum_eq_zero fun w hw => if_neg (distinct w hw), zero_add]

/-- Once the initial weights are extended to the copied-pad homes, every
physical pad variation has zero contribution to the statement target. -/
theorem statementPadTargetFixed (tape : ClearTape K) (binary : ∀ a : K, a + a = 0)
    (occupied : ℕ) (capacity : 1216 + (occupied - 88) ≤ 1680)
    (fits : 3072 ≤ 2 ^ tape.packedLog) (data : ℕ → K)
    (weights : tape.initialWeight = extendDataWeights (2 ^ tape.packedLog) occupied data)
    (pad : PadWords K) :
    tape.statementPadTarget occupied pad = 0 := by
  simp only [statementPadTarget, LinearMap.comp_apply, statementTarget, dotRead,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, readWord, LinearMap.coe_mk,
    AddHom.coe_mk, weights, extendDataWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro word member
  obtain ⟨inDomain, inData, groupRange⟩ := Finset.mem_filter.mp member
  let copy := dataGroupCopy (word / 16)
  have valid : copy < 1680 := dataGroupCopyValid occupied _ capacity groupRange
  have homeBound := copyHomeBound copy valid
  have homeIn : home copy ∈ Finset.range (2 ^ tape.packedLog) :=
    Finset.mem_range.mpr (homeBound.trans_le fits)
  have padEq : maskedPadSource occupied pad word = maskedPadSource occupied pad (home copy) :=
    DFunLike.congr_fun (maskedDataPadMatchesHome occupied (word / 16) ⟨word % 16, by omega⟩
      (by omega) groupRange valid) pad
  change (∑ destination ∈ Finset.range (2 ^ tape.packedLog),
    ((if destination = word then data word else 0) +
      (if destination = home copy then data word else 0)) *
        maskedPadSource occupied pad destination) = 0
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    if_pos inDomain, if_pos homeIn, padEq, binary]

/-- The claim immediately after the last fold, with the statement target
held fixed on differences. -/
noncomputable def terminalSumcheckRelation (tape : ClearTape K) :
    (tape.FieldSite → K) →ₗ[K] K :=
  (tape.replayPre 7 (tape.replayClaim 7)).comp (LinearMap.inr K K (tape.FieldSite → K))

set_option maxRecDepth 1024 in
/-- The terminal pre-batch claim is a further relation when both the
statement target and final folded message are fixed. -/
theorem terminalSumcheckFixed (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (wide : 8 ≤ tape.packedLog) (occupied : ℕ) (pad : PadWords K)
    (targetFixed : tape.statementPadTarget occupied pad = 0)
    (finalFixed : finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
      (weights16 (fun j => tape.challenge (4 + j))) pad = 0) :
    tape.terminalSumcheckRelation (tape.remainingPadView basis occupied pad) = 0 := by
  change tape.statementTarget (maskedPadSource occupied pad) = 0 at targetFixed
  have replay := replayPreDense basis tape binary wide 7 (maskedPadSource occupied pad)
  have lastIndex : (7 : Fin 8).val = 7 := rfl
  rw [targetFixed, lastIndex] at replay
  have fields :
      (LinearMap.pi (clearField basis tape)) (maskedPadSource occupied pad) =
        fun site => tape.clearField basis site (maskedPadSource occupied pad) := by
    funext site
    rfl
  simp only [terminalSumcheckRelation, LinearMap.comp_apply, LinearMap.inr_apply,
    remainingPadView, fields]
  rw [replay]
  unfold beforeBatch
  rw [lastIndex]
  simp only [dotRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro b hb
  let index : Fin (2 ^ (tape.packedLog - 8)) := ⟨b, Finset.mem_range.mp hb⟩
  have indexVal : index.val = b := rfl
  have value := foldedReadFinal tape binary occupied pad index
  rw [finalFixed, Pi.zero_apply, indexVal] at value
  rw [value, mul_zero]

/-- A normalized linear reading of each terminal DEEP pair. -/
noncomputable def terminalRelations (tape : ClearTape K) :
    (tape.FieldSite → K) →ₗ[K] (Fin (tape.deepPoints 7).length → K) :=
  LinearMap.pi fun j =>
    (1 - tape.challenge 7) • LinearMap.proj (tape.terminalSite j 0) +
      tape.challenge 7 • LinearMap.proj (tape.terminalSite j 1)

theorem terminalRelationsSurj (tape : ClearTape K) :
    Function.Surjective tape.terminalRelations := by
  classical
  intro target
  let side : Fin 2 := if tape.challenge 7 = 0 then 0 else 1
  let weight : K := if tape.challenge 7 = 0 then 1 else tape.challenge 7
  let slot := fun j => tape.terminalSite j side
  have inj : Function.Injective slot := by
    intro i j eq
    change tape.terminalSite i side = tape.terminalSite j side at eq
    simpa [terminalSite, deepSite] using eq
  let values := fun j => target j / weight
  let view := Function.extend slot values 0
  refine ⟨view, ?_⟩
  funext j
  change (1 - tape.challenge 7) * view (tape.terminalSite j 0) +
    tape.challenge 7 * view (tape.terminalSite j 1) = target j
  have read : view (tape.terminalSite j side) = target j / weight :=
    inj.extend_apply values 0 j
  by_cases h : tape.challenge 7 = 0
  · have zeroSide : side = 0 := if_pos h
    rw [zeroSide] at read
    simp only [h, sub_zero, one_mul, zero_mul, add_zero, read, weight, if_pos h, div_one]
  · have oneSide : side = 1 := if_neg h
    have scalar : weight = tape.challenge 7 := if_neg h
    rw [oneSide, scalar] at read
    have unused : ¬∃ i, slot i = tape.terminalSite j 0 := by
      rintro ⟨i, eq⟩
      change tape.terminalSite i side = tape.terminalSite j 0 at eq
      simp [terminalSite, deepSite, oneSide] at eq
    have zero : view (tape.terminalSite j 0) = 0 :=
      Function.extend_apply' values (0 : tape.FieldSite → K) _ unused
    rw [zero, mul_zero, zero_add, read, mul_div_cancel₀ _ h]

private theorem terminalConstantResponse (tape : ClearTape K) (binary : ∀ a : K, a + a = 0) :
    ∃ view : tape.FieldSite → K,
      tape.terminalRelations view = 0 ∧ tape.terminalSumcheckRelation view = 1 := by
  classical
  let unit : tape.FieldSite → K := Pi.single (tape.sumcheckSite 7 false) 1
  have zeroDeep (i : Fin 8) (j : Fin (tape.deepPoints i).length) (side : Fin 2) :
      unit (tape.deepSite i j side) = 0 := by
    simp [unit, deepSite, sumcheckSite]
  have zeroSumcheck (i : Fin 8) (earlier : i.val < 7) (quad : Bool) :
      unit (tape.sumcheckSite i quad) = 0 := by
    have distinct : i ≠ 7 := by
      intro eq
      subst i
      exact Nat.lt_irrefl 7 earlier
    simp [unit, sumcheckSite, distinct]
  have earlierClaims (n : ℕ) (before : n ≤ 7) : tape.replayClaim n (0, unit) = 0 := by
    induction n with
    | zero =>
      simp [replayClaim, readClear, unit, sumcheckSite]
    | succ n ih =>
      have inside : n < 8 := by omega
      let i : Fin 8 := ⟨n, inside⟩
      have earlier : i.val < 7 := by dsimp [i]; omega
      rw [replayClaim, dif_pos inside, replayBatchEval tape binary]
      have pre : tape.replayPre i (tape.replayClaim n) (0, unit) = 0 := by
        simp only [replayPre, readClear, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply, ih (by omega),
          zeroSumcheck i earlier, mul_zero, add_zero]
      rw [pre]
      unfold afterBatch
      simp only [zeroDeep, bindPair, add_zero, mul_zero, Finset.sum_const_zero, zero_add]
      split_ifs <;> simp [unit, sumcheckSite]
  refine ⟨unit, ?_, ?_⟩
  · funext j
    simp [terminalRelations, show tape.terminalSite j 0 = tape.deepSite 7 j 0 from rfl,
      show tape.terminalSite j 1 = tape.deepSite 7 j 1 from rfl, zeroDeep]
  · simp only [terminalSumcheckRelation, LinearMap.comp_apply, LinearMap.inr_apply,
      replayPre, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, readClear,
      LinearMap.snd_apply, LinearMap.proj_apply]
    have earlier := earlierClaims 7 (by decide)
    rw [earlier]
    simp [unit, sumcheckSite]

/-- The terminal claim contributes one relation independent of the
terminal DEEP relations. Its coefficient on the last constant is one. -/
theorem terminalCombinedRelationsSurj (tape : ClearTape K) (binary : ∀ a : K, a + a = 0) :
    Function.Surjective (tape.terminalRelations.prod tape.terminalSumcheckRelation) := by
  obtain ⟨unit, deepZero, constantOne⟩ := terminalConstantResponse tape binary
  intro target
  obtain ⟨view, deep⟩ := tape.terminalRelationsSurj target.1
  let coeff := target.2 - tape.terminalSumcheckRelation view
  refine ⟨view + coeff • unit, Prod.ext ?_ ?_⟩
  · change tape.terminalRelations (view + coeff • unit) = _
    rw [map_add, map_smul, deep, deepZero, smul_zero, add_zero]
  · change tape.terminalSumcheckRelation (view + coeff • unit) = _
    rw [map_add, map_smul, constantOne, smul_eq_mul, mul_one]
    dsimp only [coeff]
    abel

/-- Once the final folded message is fixed, each last-round sample supplies
one independent relation on the remaining clear field coordinates. -/
theorem terminalRelationsFixed (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (occupied : ℕ) (pad : PadWords K)
    (fixed : finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
      (weights16 (fun j => tape.challenge (4 + j))) pad = 0) :
    tape.terminalRelations (tape.remainingPadView basis occupied pad) = 0 := by
  funext j
  change (1 - tape.challenge 7) *
      (tape.clearField basis (tape.terminalSite j 0) (maskedPadSource occupied pad)) +
    tape.challenge 7 *
      (tape.clearField basis (tape.terminalSite j 1) (maskedPadSource occupied pad)) = 0
  rw [← bindPairWeighted binary, terminalPairEval basis tape binary]
  simp only [dotRead, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have value := foldedReadFinal tape binary occupied pad
    (⟨b, Finset.mem_range.mp hb⟩ : Fin (2 ^ (tape.packedLog - 8)))
  rw [fixed, Pi.zero_apply] at value
  rw [value, mul_zero]

/-- The rank of any variation of the remaining field view at fixed final
message loses at least one coordinate for each terminal DEEP sample. -/
theorem terminalRankCeiling (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (occupied : ℕ) (D : Type*)
    [AddCommGroup D] [Module K D] (lift : D →ₗ[K] PadWords K)
    (fixed : ∀ d, finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
      (weights16 (fun j => tape.challenge (4 + j))) (lift d) = 0) :
    finrank K (range ((tape.remainingPadView basis occupied).comp lift)) +
        (tape.deepPoints 7).length ≤ Fintype.card tape.FieldSite := by
  have inclusion : range ((tape.remainingPadView basis occupied).comp lift) ≤
      ker tape.terminalRelations := by
    rintro _ ⟨d, rfl⟩
    exact mem_ker.mpr (terminalRelationsFixed basis tape binary occupied (lift d) (fixed d))
  have lower := Submodule.finrank_mono inclusion
  have rank := finrank_range_add_finrank_ker tape.terminalRelations
  rw [range_eq_top.mpr tape.terminalRelationsSurj, finrank_top,
    finrank_fintype_fun_eq_card K, finrank_fintype_fun_eq_card K, Fintype.card_fin] at rank
  omega

set_option maxRecDepth 1024 in
/-- The fixed statement target supplies the extra terminal sumcheck
relation, reducing the clear rank ceiling by one more coordinate. -/
theorem terminalSumcheckRankCeiling (basis : ℕ → K) (tape : ClearTape K)
    (binary : ∀ a : K, a + a = 0) (wide : 8 ≤ tape.packedLog) (occupied : ℕ) (D : Type*)
    [AddCommGroup D] [Module K D] (lift : D →ₗ[K] PadWords K)
    (targetFixed : ∀ d, tape.statementPadTarget occupied (lift d) = 0)
    (finalFixed : ∀ d, finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
      (weights16 (fun j => tape.challenge (4 + j))) (lift d) = 0) :
    finrank K (range ((tape.remainingPadView basis occupied).comp lift)) +
        (tape.deepPoints 7).length + 1 ≤ Fintype.card tape.FieldSite := by
  let relations := tape.terminalRelations.prod tape.terminalSumcheckRelation
  have inclusion : range ((tape.remainingPadView basis occupied).comp lift) ≤ ker relations := by
    rintro _ ⟨d, rfl⟩
    rw [mem_ker]
    apply Prod.ext
    · change tape.terminalRelations (tape.remainingPadView basis occupied (lift d)) = 0
      exact terminalRelationsFixed basis tape binary occupied (lift d) (finalFixed d)
    · change tape.terminalSumcheckRelation (tape.remainingPadView basis occupied (lift d)) = 0
      exact terminalSumcheckFixed basis tape binary wide occupied (lift d) (targetFixed d)
        (finalFixed d)
  have lower := Submodule.finrank_mono inclusion
  have rank := finrank_range_add_finrank_ker relations
  rw [range_eq_top.mpr (terminalCombinedRelationsSurj tape binary), finrank_top,
    Module.finrank_prod, finrank_self, finrank_fintype_fun_eq_card K, Fintype.card_fin,
    finrank_fintype_fun_eq_card K] at rank
  omega

/-- Specialize the rank implication to the dense BEEP field projection. One
rank budget at the fixed tape yields two residual field dimensions at each
unopened second-tree position. -/
theorem clearPadRank [DecidableEq K] (basis : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (tape : ClearTape K) (rate occupied : ℕ) (queries : Finset ℕ)
    (independent : ∀ i < tape.packedLog - 8 + rate, ¬ binarySpan basis i (basis i))
    (wide : 7 ≤ tape.packedLog - 8) (fit : 88 ≤ occupied) (queryBudget : queries.card ≤ 28)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (tape.packedLog - 8 + rate))
    (nonzero : ∀ i < 4, tape.challenge i ≠ 0) :
    let log := tape.packedLog - 8
    let final := fun i => tape.challenge (4 + i)
    let rows := retainedPadView basis log rate occupied queries
      (weights16 tape.challenge) (weights16 final)
    let leaf := secondPadRow basis log rate occupied (weights16 tape.challenge)
    let other := tape.remainingPadView basis occupied
    let point := rowOffset basis (log + rate)
    let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
    ∃ lo hi : (Fin 59 → ker (foldLinear (weights16 final))) →ₗ[K] PadWords K,
      (∀ c q, leaf q (lo c) = ∑ j, (p j).eval (point q) • (c j).val) ∧
      (∀ c q, leaf q (hi c) = point q • leaf q (lo c)) ∧
      (finrank K (residual rows other) + finrank K (range (other.comp lo)) ≤
        finrank K (range ((other.comp lo).prod (other.comp hi))) + 13 →
        ∀ closed < 2 ^ (log + rate), closed ∉ queries →
          2 ≤ finrank K (residual (rows.prod other) (leaf closed))) :=
  physicalPairedCertificate basis binary (tape.packedLog - 8) rate occupied independent wide fit
    queries queryBudget inDomain tape.challenge (fun i => tape.challenge (4 + i)) nonzero
    (tape.remainingPadView basis occupied)

/-- For the full dense field projection, a conservative check uses the
number of clear field sites instead of computing the rank of the clear map
restricted to the retained-view kernel. -/
theorem clearAugmentedRank [DecidableEq K] (basis : ℕ → K) (binary : ∀ a : K, a + a = 0)
    (tape : ClearTape K) (rate occupied : ℕ) (queries : Finset ℕ)
    (independent : ∀ i < tape.packedLog - 8 + rate, ¬ binarySpan basis i (basis i))
    (wide : 7 ≤ tape.packedLog - 8) (fit : 88 ≤ occupied) (queryBudget : queries.card ≤ 28)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (tape.packedLog - 8 + rate))
    (nonzero : ∀ i < 4, tape.challenge i ≠ 0) :
    let log := tape.packedLog - 8
    let final := fun i => tape.challenge (4 + i)
    let rows := retainedPadView basis log rate occupied queries
      (weights16 tape.challenge) (weights16 final)
    let leaf := secondPadRow basis log rate occupied (weights16 tape.challenge)
    let other := tape.remainingPadView basis occupied
    let point := rowOffset basis (log + rate)
    let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
    let C := (Fin 59 → ker (foldLinear (weights16 final))) × (Fin 80 → Fin 15 → K)
    ∃ lo hi : C →ₗ[K] PadWords K,
      (∀ c q, leaf q (lo c) = ∑ j, (p j).eval (point q) • (c.1 j).val) ∧
      ∀ closed < 2 ^ (log + rate), closed ∉ queries →
        let stackRank := finrank K (range ((other.comp lo).prod (other.comp hi)))
        let rowRank := finrank K (residual (rows.prod other) (leaf closed))
        let fields := Fintype.card (FieldSite tape)
        (15 + stackRank ≤ rowRank + fields + finrank K (range (other.comp lo))) ∧
        (15 + stackRank + 2 * (tape.deepPoints 7).length ≤ rowRank + 2 * fields) := by
  let rows := retainedPadView basis (tape.packedLog - 8) rate occupied queries
    (weights16 tape.challenge) (weights16 (fun i => tape.challenge (4 + i)))
  let leaf := secondPadRow basis (tape.packedLog - 8) rate occupied (weights16 tape.challenge)
  let other := tape.remainingPadView basis occupied
  obtain ⟨lo, hi, eval, quiet, bound⟩ :=
    physicalAugmentedCertificate basis binary (tape.packedLog - 8) rate occupied independent
      wide fit queries queryBudget inDomain tape.challenge (fun i => tape.challenge (4 + i))
      nonzero other
  refine ⟨lo, hi, eval, ?_⟩
  intro closed valid unopened
  have observed := bound closed valid unopened
  have fixed (c : _) : finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
      (weights16 (fun i => tape.challenge (4 + i))) (lo c) = 0 :=
    congrArg Prod.snd (quiet c).1
  have fixedRows (pad : ker rows) : finalPadWords (tape.packedLog - 8) occupied
      (weights16 tape.challenge) (weights16 (fun i => tape.challenge (4 + i))) pad.val = 0 :=
    congrArg Prod.snd (mem_ker.mp pad.property)
  have lowCeiling := terminalRankCeiling basis tape binary occupied _ lo fixed
  have viewCeiling := terminalRankCeiling basis tape binary occupied _ (ker rows).subtype fixedRows
  change finrank K (range (other.comp lo)) + (tape.deepPoints 7).length ≤
    Fintype.card tape.FieldSite at lowCeiling
  change finrank K (residual rows other) + (tape.deepPoints 7).length ≤
    Fintype.card tape.FieldSite at viewCeiling
  change 15 + finrank K (range ((other.comp lo).prod (other.comp hi))) ≤
    finrank K (residual (rows.prod other) (leaf closed)) +
      finrank K (residual rows other) + finrank K (range (other.comp lo)) at observed
  constructor
  · change 15 + finrank K (range ((other.comp lo).prod (other.comp hi))) ≤
      finrank K (residual (rows.prod other) (leaf closed)) + Fintype.card tape.FieldSite +
        finrank K (range (other.comp lo))
    omega
  · change 15 + finrank K (range ((other.comp lo).prod (other.comp hi))) +
      2 * (tape.deepPoints 7).length ≤
        finrank K (residual (rows.prod other) (leaf closed)) + 2 * Fintype.card tape.FieldSite
    omega

/-- The augmented rank certificate with both the terminal claim and DEEP
relations included in the rank ceiling. -/
theorem clearAugmentedRankAtFixedStatement [DecidableEq K] (basis : ℕ → K)
    (binary : ∀ a : K, a + a = 0) (tape : ClearTape K) (rate occupied : ℕ)
    (queries : Finset ℕ)
    (independent : ∀ i < tape.packedLog - 8 + rate, ¬ binarySpan basis i (basis i))
    (wide : 7 ≤ tape.packedLog - 8) (fit : 88 ≤ occupied) (queryBudget : queries.card ≤ 28)
    (inDomain : ∀ q ∈ queries, q < 2 ^ (tape.packedLog - 8 + rate))
    (nonzero : ∀ i < 4, tape.challenge i ≠ 0)
    (capacity : 1216 + (occupied - 88) ≤ 1680) (data : ℕ → K)
    (weights : tape.initialWeight = extendDataWeights (2 ^ tape.packedLog) occupied data) :
    let log := tape.packedLog - 8
    let final := fun i => tape.challenge (4 + i)
    let rows := retainedPadView basis log rate occupied queries
      (weights16 tape.challenge) (weights16 final)
    let leaf := secondPadRow basis log rate occupied (weights16 tape.challenge)
    let other := tape.remainingPadView basis occupied
    let point := rowOffset basis (log + rate)
    let p := fun j : Fin 59 => Lagrange.nodal (queries.image point) _root_.id * X ^ j.val
    let C := (Fin 59 → ker (foldLinear (weights16 final))) × (Fin 80 → Fin 15 → K)
    ∃ lo hi : C →ₗ[K] PadWords K,
      (∀ c q, leaf q (lo c) = ∑ j, (p j).eval (point q) • (c.1 j).val) ∧
      ∀ closed < 2 ^ (log + rate), closed ∉ queries →
        let stackRank := finrank K (range ((other.comp lo).prod (other.comp hi)))
        let rowRank := finrank K (residual (rows.prod other) (leaf closed))
        15 + stackRank + 2 * ((tape.deepPoints 7).length + 1) ≤
          rowRank + 2 * Fintype.card (FieldSite tape) := by
  let rows := retainedPadView basis (tape.packedLog - 8) rate occupied queries
    (weights16 tape.challenge) (weights16 (fun i => tape.challenge (4 + i)))
  let leaf := secondPadRow basis (tape.packedLog - 8) rate occupied (weights16 tape.challenge)
  let other := tape.remainingPadView basis occupied
  obtain ⟨lo, hi, eval, quiet, bound⟩ :=
    physicalAugmentedCertificate basis binary (tape.packedLog - 8) rate occupied independent
      wide fit queries queryBudget inDomain tape.challenge (fun i => tape.challenge (4 + i))
      nonzero other
  refine ⟨lo, hi, eval, ?_⟩
  intro closed valid unopened
  have fitsPrefix : 3072 ≤ 2 ^ tape.packedLog :=
    (by decide : 3072 ≤ 2 ^ (15 : ℕ)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have targetZero := tape.statementPadTargetFixed binary occupied capacity fitsPrefix data weights
  have fixed (c : _) : finalPadWords (tape.packedLog - 8) occupied (weights16 tape.challenge)
      (weights16 (fun i => tape.challenge (4 + i))) (lo c) = 0 :=
    congrArg Prod.snd (quiet c).1
  have fixedRows (pad : ker rows) : finalPadWords (tape.packedLog - 8) occupied
      (weights16 tape.challenge) (weights16 (fun i => tape.challenge (4 + i))) pad.val = 0 :=
    congrArg Prod.snd (mem_ker.mp pad.property)
  have lowCeiling := terminalSumcheckRankCeiling basis tape binary (by omega) occupied _ lo
    (fun c => targetZero (lo c)) fixed
  have viewCeiling := terminalSumcheckRankCeiling basis tape binary (by omega) occupied _
    (ker rows).subtype (fun d => targetZero d.val) fixedRows
  change finrank K (range (other.comp lo)) + (tape.deepPoints 7).length + 1 ≤
    Fintype.card tape.FieldSite at lowCeiling
  change finrank K (residual rows other) + (tape.deepPoints 7).length + 1 ≤
    Fintype.card tape.FieldSite at viewCeiling
  have observed := bound closed valid unopened
  change 15 + finrank K (range ((other.comp lo).prod (other.comp hi))) ≤
    finrank K (residual (rows.prod other) (leaf closed)) +
      finrank K (residual rows other) + finrank K (range (other.comp lo)) at observed
  change 15 + finrank K (range ((other.comp lo).prod (other.comp hi))) +
    2 * ((tape.deepPoints 7).length + 1) ≤
      finrank K (residual (rows.prod other) (leaf closed)) + 2 * Fintype.card tape.FieldSite
  omega

end ClearTape

#print axioms ClearTape.foldedReadEval
#print axioms ClearTape.foldedReadNext
#print axioms ClearTape.firstQueryFoldReading
#print axioms ClearTape.firstQueryPadFoldReading
#print axioms ClearTape.foldedReadSwitch
#print axioms ClearTape.foldedReadFinal
#print axioms ClearTape.deepPairEval
#print axioms ClearTape.denseSumcheckStep
#print axioms ClearTape.denseBatchStep
#print axioms ClearTape.pulseSumcheckKernel
#print axioms ClearTape.replayClaimDense
#print axioms ClearTape.extendDataWeightsAtData
#print axioms ClearTape.extendDataWeightsAtHome
#print axioms ClearTape.statementPadTargetFixed
#print axioms ClearTape.terminalPairEval
#print axioms ClearTape.terminalSumcheckFixed
#print axioms ClearTape.terminalRankCeiling
#print axioms ClearTape.terminalSumcheckRankCeiling
#print axioms ClearTape.clearPadRank
#print axioms ClearTape.clearAugmentedRank
#print axioms ClearTape.clearAugmentedRankAtFixedStatement

end Hinoki.SecondTreeHiding
