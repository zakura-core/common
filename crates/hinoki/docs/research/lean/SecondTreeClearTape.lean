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

end ClearTape

#print axioms ClearTape.foldedReadEval
#print axioms ClearTape.foldedReadSwitch
#print axioms ClearTape.foldedReadFinal
#print axioms ClearTape.clearPadRank

end Hinoki.SecondTreeHiding
