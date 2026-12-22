/-
  Joint field-message simulation for the W375 layer, conditional on Hinoki's
  surrounding protocol. Lean 4.36.0, Std only. From docs/hinoki:
    out=$(mktemp -d)
    lean -DwarningAsError=true -o "$out/W375Layer.olean" W375Layer.lean
    LEAN_PATH="$out" lean -DwarningAsError=true W375Joint.lean

  The ideal experiment fixes the public instance and exposes the two initial
  BEEP binding evaluations BEFORE the layer, then adaptive linear responses
  AFTER it. The layer and all responses share one committed payload and one
  compact pad vector. Root and authentication simulation, earlier reductions,
  and extraction of the actual rows from the implementation are external
  obligations. The concluding result conditionalZK is a finite-distribution
  reduction. It does not prove end-to-end zero knowledge for Hinoki.

  What the extra layer pays
  * recoveredLayer checks algebraic cancellation at the binary claim under
    the honest fold and stream assumptions. The projection model is separate.
  * pathwise recovers 49 independent fields, accounts for 51 stored words
    through an arbitrary payload function, and replays adaptive queries using
    ONE pad translation per simulated path. There is no extra error term
    from this permutation. The payload can include correlated product words.
  * W375Ring.lean transports the expanded field claim through batching and
    ring switching under explicit wiring and clear sumcheck assumptions.
    W375Coverage.lean bounds the final-message part of the enlarged map.
    The remaining disclosures still need a simultaneous coverage bound.
    W375Opening.lean proves an exact public check for joint correction
    over all payloads meeting one opening. W375Paths.lean bounds the
    final part under independent uniform folds and counts the remaining
    failures on simulator tapes. Run both after W375Coverage in that order.
    W375Salted and W375Composition prove the authentication bound under
    two ideal classical oracles. Build them in order after W375Joint.
    W375Replay combines these results after W375Paths, W375Composition
    and W375Validation. Its wideReplay keeps residual joint failures explicit.
    W375Schedule follows W375Replay. It bounds exceptional batching values
    for certified wide schedules and charges all unclassified tapes in full.
    For independent field challenges, build W375Concrete, W375Carry,
    W375Difference, W375Target, W375Uniform, W375Hiding and W375Marginal
    after W375Schedule, in that order. Concrete.jointHiding compares the
    two field views on one fixed opening. Concrete.concreteBound counts
    reference failures on full projections separately. No small bound on
    their frequency is established here.
    After W375Marginal build W375MixerLine, W375ScaleCount, W375Sampling,
    W375MixerAverage, W375MixerHiding, W375Reserve, W375FirstLoss and
    W375MixerBudget in order. RandomMixer.averagedFailure averages over
    raw words and accepted scales. RandomMixer.target requires bounds on
    two placement and challenge frequencies. W375Bias after W375Sampling
    compares residue pattern weights with the uniform model.
    After W375MixerBudget build W375Columns, W375MessageSpan,
    W375ShuffleCount, W375Obstruction, W375DrawBudget and W375Scan.
    RandomMixer.exactObstruction characterizes failure without quantifying
    over accepted scales. RandomMixer.messageCompletion covers the final
    message alone for all placements. RandomMixer.fromScan gives a
    conditional bound of 2^-122. The full schedule still needs a proof
    of the moving and grouped span conditions outside the exclusions.
    After W375Scan build W375BatchLine, W375BatchRank, W375BatchCount,
    W375Pivots, W375PinException, W375CarryBasis, W375LocalRank,
    W375ResponseWitness, W375Independence, W375FirstFold and W375LocalLimit.
    BatchLine.concreteIndependence gives an exact
    per-draw test. Independence at reference multiplier zero cannot
    hold for every draw, as BatchLine.zeroPins shows. BatchLine.rankBounds
    separates failures caused by random additive weights from classes
    admitting no successful assignment. BatchLine.noLocalReference rules
    out forcing the full first folded message to vanish outside the
    allowed exceptions. BatchLine.responseIff instead preserves the
    later answers and constructs witnesses whenever the pivot test passes.
    Next build W375PinLeaves, W375PinMass, W375Coincidence and
    W375ReferenceLimit. With distinct field encodings for query positions,
    BatchLine.noPassingReference and BatchLine.noResponseReference refute
    the 47-exclusion premises of BatchLine.obstruction and
    BatchLine.fromResponses. This limits the zero multiplier certificate.
    The numerical joint hiding bound remains open.
    For a direct bound after W375MixerHiding, build W375Interpolation,
    W375Direct, W375DirectTest and W375DirectHiding in order. Direct.joint
    uses one pad correction for the payload difference on the full wire.
    For each mixer and draw, Direct.dichotomy uses 31 nonzero multipliers
    to distinguish at most 15 failures from at most 15 successes over
    the entire field. Neither case assumes row independence. If q = 2^128
    and p is the fraction of mixer and draw choices with at most 15
    successes, the advantage is at most 15/q + (1 - 15/q) p. Direct.target
    gives 2^-120 conditional on (q - 15) p ≤ 241. Bounding p uniformly
    over payload pairs with a common opening remains necessary for this
    route. The independent sampling model does not certify the Rust XOF.
    After W375DirectHiding, W375BatchCount and W375ReferenceLimit build
    W375DirectRank, W375DirectClass, W375DirectBudget, W375ScaleFiber,
    W375FiberColumn, W375FiberLoss, W375FiberBudget, W375PadQuery and
    W375DirectSampling.
    Direct.averaged charges at most 15/(q-1) for the 79 additive weights
    within covered classes. Direct.scaleBudget groups scales by the
    extended target vector. Within a supported group the chance of lost
    coverage is at most 2^-234. Direct.directBudget proves
      p ≤ 16/(q-15) + fraction of unsupported samples.
    Support requires a set of moving rows that can vary independently
    with the fixed rows held constant, with no additional independent
    response from the payload difference. The chosen rows and fixed
    disclosures must admit a pad assignment preserving the extended
    target. For each pad, either its scale changes preserve coverage or
    a completion exists without it. Direct.queryInvariant handles the
    first sixteen pads when a first query evaluates at zero.
    Direct.fromSpanPlan charges 62/q
    for pin coincidences, 1/q for shuffle stalls and 162/q for other
    field equalities. The plan proving support elsewhere is missing.
    These counts do not establish the unconditional numerical target.

    After W375Pivots and W375FiberBudget, build W375PadSolver,
    W375TargetMoves, W375ColumnExchange, W375SpanSearch, W375LowRows,
    W375FixedWitness and W375RowStep in order. Direct.Witness.lowWitness
    handles the first eight message blocks and first queries in the low
    subspace together at the sampled scales. For the full 1,249 fixed
    rows, fixedWitness constructs one correction per input if search
    succeeds. exactSearch proves completeness at the sampled target,
    including with a reserved pad. Projected coordinate directions
    suffice because exchange replaces one pad column at a time.
    stagedSearch requires the same candidate for the fixed rows and
    each selected sumcheck row. The search is exponential and does
    not establish success for every draw required by SpanPlan.

    After W375FixedWitness, build W375FixedPrefix, W375FreshPad,
    W375NeutralPair, W375PadRoom, W375FixedAssembly, W375FixedLayout,
    W375FixedConstruction and W375LocalSpan in order. The greedy
    construction processes pad-only equations first. prefixOnly proves
    the cutoffs for both pin types, all DEEP rounds, both query types
    and the first eight message blocks. layoutMem covers all fixed rows.
    Each step tries the current columns, then one zero-weight address
    or a pair at an unused anchor. preserved proves that every step
    keeps the entire extended target. Under FixedReady, jointFixed
    gives a common correction and fixedRobust handles deletion of
    each pad or proves invariance. localComplete shows that a missed
    pivot cannot be supplied by changing only unused anchors. Earlier
    choices may matter. FixedReady for the required draws remains
    open. This finite specification has no runtime bound for BEEP.

  * A separate average bound uses the original shuffle words and
    accepted nonzero scales. After W375LocalSpan and W375DirectSampling
    run W375FixedResidual, W375ScaleEquations, W375RowForms,
    W375DenseResidual, W375SupportPatterns, W375PatternShuffle,
    W375FixedSampling, W375ShortShuffle, W375ShortCombinations,
    W375FixedBudget, W375MessageLanes (also needs W375MessageSpan),
    W375MessageResidual and W375ReadyBound in order.
    fixedReduction gives FixedReady for every claim outside three
    events. A zero or one fold costs at most 16 / 2^128. chargedBudget
    bounds compression and scale cancellation by 2^-242. coveredBound
    combines those costs for failures outside Remaining. Remaining
    requires a combination beyond the message span, supported on fewer
    than 17820 data positions and at most 1251 anchors, vanishing on
    all but at most one mixer column. Every representation by at most
    392 rows must also meet the stricter support cutoff in Narrow.
    Its probability is open. This average bound does not construct
    the pointwise guesses and scan required by SpanPlan.

  * After W375ReadyBound run W375EvaluationSplit, W375BlockDistance,
    W375SupportFloor, W375BlockRigidity, W375PadSupport, W375SparseSupport,
    W375EvaluationSpread and W375QuerySupport. For folds outside zero
    and one, splitFixed separates the six evaluation families from the
    final messages. Divide each data coefficient by its nonzero message
    weight. In each block a message cancels at most the most frequent
    ratio. supportFloor and attainFloor prove the sum of the remaining
    counts is the exact minimum over message adjustments alone.
    remainingSupport also requires at least one live data address per
    active pad except the reserved one. After the minimizing adjustment,
    at most 147 message rows suffice for the difference, including eight
    pad blocks. remainingSpread forces a strict majority ratio in at
    least 109 of 248 data blocks. shortSpread allows at most one block
    without such a majority for representations by at most 16 rows.
    restrictedSupport covers first queries and initial DEEP halves
    using up to eight residue classes modulo 16, plus pad-only rows.
    The lower bounds depend on the evaluation combination. Bounding
    how often the remaining combinations satisfy all constraints is open.

  * After W375QuerySupport and W375LocalLimit run W375NovelMass,
    W375BasisBits, W375PairTest, W375PairSpread, W375OuterProbe,
    W375OuterMass, W375PairQueries, W375LaterTests, W375QueryMajority,
    W375QueryPads, W375QueryResidual and W375MajorityBudget.
    patternMass proves the evaluation-only majority condition holds
    on every draw with non-Boolean folds. The first lane of a first
    query has a zero majority in every data block and lies outside the
    message span. This alone says nothing about column cancellation.
    BinaryWords assumes injective position encoding, zero and addition
    of a fresh high bit. regularBits derives the twelve nonzero basis
    normalizers. Under these laws, queryCharged covers any combination
    within one first opening, across all 16 lanes, in the mixer budget.
    For one nonzero binding term or one round-zero DEEP point with
    nonzero pair response, the pair tests cancel arbitrary later rows.
    The quadratic tower has at most 2048 roots at level 11 per point.
    Across two pins and six DEEP points plus two fold equalities,
    majorityMass costs at most 16386 / 2^128 on interior draws, measured
    against all draws. Outside that exception, even adding first queries
    on three lane pairs leaves at least 19840 live data coordinates.
    jointCovered bounds FixedReady failures outside Unresolved by
    16402 / 2^128 + 2^-242 including the fold exclusions. This exceeds
    the desired budget. The experiment uses independent field words and sorted
    distinct positions. The Rust transcript and encoding laws remain
    external to Lean.

  * Continue with W375NovelMoments, W375MomentBlocks, W375WordMoments,
    W375PadCode, W375MomentCount, W375ConcreteMoments, W375MixedSchedule,
    W375AllLanes, W375IsolatedPoint and W375MixedBudget.
    The 39 first-stage points are the two pins raised to the 16th power,
    six round-zero DEEP samples raised to the eighth power and 31 first
    query positions. For each of 16 lanes, interpolation recovers the
    functional from the first 39 pad values even when points repeat.
    Each additional nonzero pad requires a loaded mixer column except
    for one reserved column. Counting the prefix supports and values
    retains these simultaneous constraints for every placement.
    mixedCost bounds cancellation with live data on any selection of
    at most 16 points by 2^-461. fullCost allows all 39 points when at
    least eight pads beyond the first 624 survive, at cost 2^-260.
    Eight live lanes suffice. Outside OuterException these follow from
    a nonzero pin or DEEP weight separated from the remaining points
    as in Separated. mixBudget bounds the union by 2^-259.
    jointMixedCovered bounds FixedReady failures outside StillOpen by
    16402 / 2^128 + 2^-242 + 2^-259.
  * Continue with W375ParityMoments, W375SilentLane, W375LaneCode,
    W375LaneLoads, W375LaneCount, W375LowPair and W375SparseBudget.
    With fewer than eight live data lanes, each parity has a silent
    lane. At a transformed point outside the first query positions,
    the pin and DEEP weights on each parity form a geometric sequence.
    Interpolation on a silent lane kills this sequence unless the
    point lies in the level-seven subspace. This includes coincidences
    because the identity holds for the sum of all weights there.
    Two low outer draws cost at most 2^-236. Otherwise 32 points
    suffice. In each active lane the first 32 pads determine every
    coefficient and each of the next three blocks contributes a live
    pad. Inactive lanes need no encoding since their data vanish and
    their pads cannot change a column anchored in an active lane.
    sparseBudget costs at most 2^-196 + 2^-236, including the low draws.
    firstStageBudget adds at most 2^-259 for the other lanes. This
    covers all first-stage combinations with live data that vanish
    on all but one mixer column. firstStageRows checks the row family.
    jointSparseCovered adds the sparse cost to jointMixedCovered.

    W375LaterWindow imports the cancellation bounds beyond this span.
    OutsideCancel allows arbitrary mixtures with earlier rows. For a
    fixed draw, laterBudget groups normalized directions by their live
    data addresses and possible mixer columns. With n addresses, m
    columns and k directions in a group, the placement factor is at
    most (m/1792)^n. The scale factor is at most the smaller of 1 and
    m*k/(2^128 - 1)^(m-1). The sum over groups remains unevaluated.

    Alternatively, laterCancellation bounds the probability by 2^-241
    plus the probability of smallSpace. This test uses draws and
    placements alone. It eliminates rows to force zeros outside the
    selected columns and checks the surviving rank, support and pairs.
    Fewer than 6000 data addresses can survive. Under Interior at most
    921 columns and fewer than 4800 data addresses can survive, since
    each of the 16 lanes must carry enough information.
    fixedCancellation gives 2^-195 plus the same probability for
    failure of universal FixedReady under BinaryWords. Bounding
    smallSpace numerically and paying the earlier draw exclusions
    within the desired budget remain open.

  What the surrounding protocol must supply
  * An efficient public setup, causal query tree and finish procedure modeling
    the two binding pins, fold coefficients, DEEP and switch evaluations,
    sampled rows and final message, with the correct opening target. The
    public strategy must not depend on the witness. No rank assumption about
    simulated paths is automatic. criterion gives the exact span test for
    the translation; finalCoordinate gives one sufficient certificate.
  * A bound on excluded paths for the actual seed and challenge distribution.
    The model never assumes that Merkle roots or authentication paths are
    linear. Salted commitments, oracle consistency, grinding, and the earlier
    and later masked reductions must be handled in the two external hybrids.
    The abort branch can be charged as bad or modeled by truncating the view.
  * The finite count bound is for a fixed public statement. Divide by the
    common number of tapes. The proof gives no concrete statistical bound
    without the above inputs, and no complexity or Rust refinement theorem.
-/
import W375Layer
open Lean.Grind
namespace Layer.Joint
set_option maxHeartbeats 800000
variable {F : Type} [Field F]

-- Local projection of the circuit mask allocation. In storage the new round
-- pads precede the old triple, and the new triple pair follows the old one.
-- The two product words are determined by the other 49 independent fields.
def words (p : Tape F) : List F :=
  let a := p.1[45]?.getD 0
  let b := p.1[46]?.getD 0
  p.1.take 45 ++ [a,b,a*b,p.2.1,p.2.2,p.2.1*p.2.2]

theorem wordsLength (p : Tape F) (hp : p.1.length = 47) : (words p).length = 51 := by
  simp [words,hp]

abbrev Pads (F : Type) := Fin 2048 → F
-- Reindex the compact message into its anchors and the rest of its slots.
-- D includes any zero padding and partially occupied final-fold blocks.
abbrev Addr (D : Type) := Sum (Fin 2048) D
structure Mixer (D F : Type) where
  anchor : D → Fin 2048
  scale : D → F

variable {D : Type}
def mix (m : Mixer D F) (x : D → F) (r : Pads F) : Addr D → F
| .inl j => r j
| .inr i => x i + m.scale i * r (m.anchor i)

-- A frozen BEEP row can be a binding evaluation, folded codeword coordinate,
-- DEEP evaluation, sumcheck coefficient, or final message coordinate.
abbrev Row (D F : Type) := List (Addr D × F)
def dot (z : Addr D → F) : Row D F → F
| [] => 0
| (i,a)::xs => a * z i + dot z xs

def add (x y : Pads F) : Pads F := fun j => x j + y j
def noise (m : Mixer D F) (r : Pads F) := dot (mix m (fun _ => 0) r)
def signal (m : Mixer D F) (x : D → F) := dot (mix m x (fun _ => 0))

theorem split (m : Mixer D F) (x : D → F) (r s : Pads F) (q : Row D F) :
    dot (mix m x (add r s)) q = signal m x q + noise m r q + noise m s q := by
  have e (i : Addr D) : mix m x (add r s) i =
      mix m x (fun _ => 0) i + mix m (fun _ => 0) r i + mix m (fun _ => 0) s i := by
    cases i <;> simp only [mix, add] <;> grind
  unfold signal noise
  induction q with
  | nil => simp only [dot]; grind
  | cons a l ih => cases a; simp only [dot,ih,e]; grind

-- Paired anchor corrections as in compact_mask::Layout::extend_weights.
def extend (m : Mixer D F) : List (D × F) → Row D F
| [] => []
| (i,a)::xs => (.inr i,a)::(.inl (m.anchor i),m.scale i*a)::extend m xs

def plain (x : D → F) : List (D × F) → F
| [] => 0
| (i,a)::xs => a*x i + plain x xs

variable [IsCharP F 2]
theorem corrected (m : Mixer D F) (x : D → F) (r : Pads F) (w : List (D × F)) :
    dot (mix m x r) (extend m w) = plain x w := by
  induction w with
  | nil => rfl
  | cons a l ih => cases a; simp only [extend,dot,mix,plain,ih];grind

-- The simulator can choose a public offset for each response. In particular,
-- a row fixed by a public opening target need not be independently uniform.
structure Query (D F : Type) where
  row : Row D F
  offset : F

inductive Tree (D F : Type) where
| stop
| ask (q : Query D F) (next : F → Tree D F)

abbrev Log (D F : Type) := List (Query D F × F)
def walk (answer : Query D F → F) : Tree D F → Log D F
| .stop => []
| .ask q next => (q,answer q)::walk answer (next (answer q))

omit [Field F] [IsCharP F 2] in
theorem replay (a b : Query D F → F) (t : Tree D F)
    (h : ∀ q ∈ (walk b t).map Prod.fst, a q = b q) : walk a t = walk b t := by
  induction t with
  | stop => rfl
  | ask q next ih =>
    have eq : a q = b q := h q (by simp [walk])
    rw [walk,walk,eq,ih (b q) (fun u hu => h u (by simp [walk,hu]))]

abbrev Pins (F : Type) := F × F
structure Public (D F : Type) where
  mixer : Mixer D F
  first : Query D F
  second : Query D F
  tau : Pins F → List F → F
  afterPins : Pins F → Tape F → Tree D F

-- The payload function installs the 51 words at their actual positions. It
-- may also include witness values, old masks and their dependent products.
structure Secret (D F : Type) where
  payload : List F → D → F
  clear : Pins F → List F → F

structure View (D F : Type) where
  pins : Pins F
  msg : Tape F
  later : Log D F

abbrev Coins (F : Type) := Tape F × Pads F
def pins (p : Public D F) (a : Query D F → F) : Pins F := (a p.first,a p.second)
def responses (p : Public D F) (v : View D F) : List (Query D F) :=
  p.first::p.second::v.later.map Prod.fst

-- At a zero sacrifice challenge the last two dummy coins are never revealed.
-- The observer may also truncate the rest of the transcript on abort.
variable [DecidableEq F]
def visible (p : Public D F) (b : Pins F) (m : Tape F) : Tape F :=
  if p.tau b m.1 = 0 then (m.1,0,0) else m

def real (p : Public D F) (w : Secret D F) (c : Coins F) : View D F :=
  let a := fun q : Query D F => dot (mix p.mixer (w.payload (words c.1)) c.2) q.row
  let b := pins p a
  let t := send (w.clear b) (p.tau b) c.1
  ⟨b,t,walk a (p.afterPins b (visible p b t))⟩

-- Public simulation is forward only. It does not solve a linear system or
-- inspect the witness. The simulated layer tape is independent of the pins.
def simulate (p : Public D F) (c : Coins F) : View D F :=
  let a := fun q : Query D F => q.offset + noise p.mixer c.2 q.row
  let b := pins p a
  ⟨b,c.1,walk a (p.afterPins b (visible p b c.1))⟩

def preimage (p : Public D F) (w : Secret D F) (v : View D F) : Tape F :=
  recover (w.clear v.pins) (p.tau v.pins) v.msg
def delta (p : Public D F) (w : Secret D F) (v : View D F) (q : Query D F) : F :=
  signal p.mixer (w.payload (words (preimage p w v))) q.row + q.offset

-- A SINGLE shift must cover both binding evaluations and every later field.
-- The shift depends on the observed path, never on undisclosed pad coordinates.
def Covers (p : Public D F) (w : Secret D F) (v : View D F) (s : Pads F) :=
  ∀ q ∈ responses p v, noise p.mixer s q.row = delta p w v q

-- The full view includes dummy abort coins only for the permutation proof.
def observe (p : Public D F) (v : View D F) : View D F :=
  {v with msg := visible p v.pins v.msg}

def transport (p : Public D F) (w : Secret D F) (s : View D F → Pads F) (c : Coins F) : Coins F :=
  let v := simulate p c
  (preimage p w v,add c.2 (s v))

omit [IsCharP F 2] in
theorem validTransport (p : Public D F) (w : Secret D F) (s : View D F → Pads F) (c : Coins F) :
    (transport p w s c).1.1.length = c.1.1.length := by
  exact (sameLength (w.clear (simulate p c).pins) [] c.1.1).2

theorem pathwise (p : Public D F) (w : Secret D F) (s : View D F → Pads F) (c : Coins F)
    (h : Covers p w (simulate p c) (s (simulate p c))) :
    real p w (transport p w s c) = simulate p c := by
  let v := simulate p c
  let a := fun q : Query D F =>
    dot (mix p.mixer (w.payload (words (preimage p w v))) (add c.2 (s v))) q.row
  let b := fun q : Query D F => q.offset + noise p.mixer c.2 q.row
  have eq : ∀ q ∈ responses p v, a q = b q := by
    intro q mem
    have sh : noise p.mixer (s v) q.row = delta p w v q := h q mem
    unfold a b
    rw [split,sh]
    unfold delta
    grind
  have hp : pins p a = v.pins :=
    Prod.ext (eq p.first (by simp [responses])) (eq p.second (by simp [responses]))
  have hm : send (w.clear v.pins) (p.tau v.pins) (preimage p w v) = v.msg :=
    (bijection _ _ _).2
  have hl : walk a (p.afterPins v.pins (visible p v.pins v.msg)) = v.later := by
    apply replay a b
    intro q mem
    have m : q ∈ v.later.map Prod.fst := mem
    exact eq q (by simp [responses,m])
  change (let z := pins p a
          let y := send (w.clear z) (p.tau z) (preimage p w v)
          View.mk z y (walk a (p.afterPins z (visible p z y)))) = v
  dsimp only
  rw [hp,hm,hl]

-- The shift is chosen by transcript. Even if different paths need different
-- corrections, two good simulated tapes cannot map to the same real tape.
theorem injectiveOnGood (p : Public D F) (w : Secret D F) (s : View D F → Pads F)
    {c d : Coins F}
    (hc : Covers p w (simulate p c) (s (simulate p c)))
    (hd : Covers p w (simulate p d) (s (simulate p d)))
    (e : transport p w s c = transport p w s d) : c = d := by
  have hv : simulate p c = simulate p d := by
    rw [← pathwise p w s c hc, ← pathwise p w s d hd,e]
  apply Prod.ext
  · exact congrArg View.msg hv
  · have ee : add c.2 (s (simulate p c)) = add d.2 (s (simulate p d)) := congrArg Prod.snd e
    rw [hv] at ee
    funext i
    have ex := congrFun ee i
    unfold add at ex
    grind

-- Finite Gaussian elimination, stated using linear functions on answer
-- vectors. The index type can be infinite. Only the finite queried rows matter.
section Span
variable {I : Type}
def axpy {A : Type} (k : F) (x y : A → F) : A → F := fun i => k*x i + y i
def Uses {A : Type} (qs : List I) (f : (I → F) → A) :=
  ∀ x y, (∀ i ∈ qs, x i = y i) → f x = f y

def LinearMap {A B : Type} (f : (A → F) → B → F) :=
  ∀ k x y, f (axpy k x y) = axpy k (f x) (f y)

-- A solver on the image, with no implication that every row is independent.
omit [DecidableEq F] in
theorem eliminate (N : Pads F → I → F) (lin : LinearMap N) (qs : List I) :
    ∃ S : (I → F) → Pads F, LinearMap S ∧ Uses qs S ∧
      ∀ r i, i ∈ qs → N (S (N r)) i = N r i := by
  induction qs with
  | nil =>
    refine ⟨fun _ _ => 0, ?_, fun _ _ _ => rfl, by simp⟩
    intro k x y; funext j; simp only [axpy];grind
  | cons i qs ih =>
    obtain ⟨S,hS,use,ok⟩ := ih
    have localS : Uses (i::qs) S := fun x y h => use x y (fun j hj => h j (by simp [hj]))
    by_cases redundant : ∀ r, N (S (N r)) i = N r i
    · refine ⟨S,hS,localS,?_⟩
      intro r j m
      rcases List.mem_cons.mp m with h | h
      · subst j; exact redundant r
      · exact ok r j h
    obtain ⟨r,hr⟩ := Classical.not_forall.mp redundant
    let d := axpy 1 r (S (N r))
    have hd (j : I) : N d j = N r j + N (S (N r)) j := by
      unfold d;rw [lin];simp only [axpy];grind
    have nz : N d i ≠ 0 := by rw [hd];grind
    let e := fun x => (x i + N (S x) i) * (N d i)⁻¹
    refine ⟨fun x => axpy (e x) d (S x),?_,?_,?_⟩
    · intro k x y
      have he : e (axpy k x y) = k * e x + e y := by
        unfold e; rw [hS,lin];simp only [axpy];grind
      dsimp only
      rw [he,hS]
      funext j; simp only [axpy];grind
    · intro x y h
      have hxy := localS x y h
      dsimp only [e]
      rw [hxy,h i (by simp)]
    · intro t j m
      rw [lin]
      change e (N t) * N d j + N (S (N t)) j = N t j
      rcases List.mem_cons.mp m with h | h
      · subst j
        have cancel := Field.inv_mul_cancel nz
        unfold e; grind
      · rw [hd,ok r j h,ok t j h];grind

def Compatible (qs : List I) (N : Pads F → I → F) (z : I → F) :=
  ∀ L : (I → F) → F, Uses qs L →
    (∀ k x y, L (axpy k x y) = k*L x + L y) →
    (∀ r, L (N r) = 0) → L z = 0

omit [DecidableEq F] in
theorem imageCriterion (qs : List I) (N : Pads F → I → F) (lin : LinearMap N) (z : I → F) :
    (∃ s, ∀ i ∈ qs, N s i = z i) ↔ Compatible qs N z := by
  constructor
  · rintro ⟨s,eq⟩ L loc _ hz
    rw [← loc _ _ eq,hz]
  · intro h
    obtain ⟨S,hS,use,ok⟩ := eliminate N lin qs
    refine ⟨S z,?_⟩
    intro i hi
    have zero := h (fun x => x i + N (S x) i)
      (by intro x y e; dsimp only; rw [use x y e,e i hi])
      (by intro k x y; rw [hS,lin];simp only [axpy];grind)
      (by intro r; rw [ok r i hi];grind)
    grind

end Span

def matrix (p : Public D F) (r : Pads F) (q : Query D F) := noise p.mixer r q.row

omit [DecidableEq F] [IsCharP F 2] in
theorem matrixLinear (p : Public D F) : LinearMap (matrix p) := by
  intro k x y
  funext q
  let f := fun r => mix p.mixer (fun _ => 0) r
  have h (i : Addr D) : f (axpy k x y) i = k * f x i + f y i := by
    cases i <;> simp only [f,mix,axpy] <;> grind
  change dot (f (axpy k x y)) q.row = k * dot (f x) q.row + dot (f y) q.row
  induction q.row with
  | nil => simp only [dot];grind
  | cons a l ih => cases a; simp only [dot,h,ih];grind

def Good (p : Public D F) (w : Secret D F) (v : View D F) :=
  Compatible (responses p v) (matrix p) (delta p w v)

theorem criterion (p : Public D F) (w : Secret D F) (v : View D F) :
    (∃ s, Covers p w v s) ↔ Good p w v :=
  imageCriterion _ _ (matrixLinear p) _

-- Finite distributions are explicit lists of equally likely tapes. Counts are
-- unnormalised. This avoids any analytic or asymptotic assumptions.
section Counts
variable {A B : Type}
def hits (l : List A) (t : A → Bool) := (l.filter t).length
def Near (r s e : Nat) := r ≤ s+e ∧ s ≤ r+e

theorem coverCount (l : List A) (nd : l.Nodup) (u : A → A)
    (good : A → Bool) (r s : A → B)
    (closed : ∀ x ∈ l, u x ∈ l)
    (agree : ∀ x ∈ l, good x = true → r (u x) = s x)
    (inj : ∀ x y, x ∈ l → y ∈ l → good x = true → good y = true → u x = u y → x = y)
    (test : B → Bool) :
    Near (hits l (test ∘ r)) (hits l (test ∘ s)) (hits l (fun x => !(good x))) := by
  have lower (t : B → Bool) :
      hits l (t ∘ s) ≤ hits l (t ∘ r) + hits l (fun x => !(good x)) := by
    let g := (l.filter good).filter (t ∘ s)
    have sub : g ⊆ l.filter good := List.filter_sublist.subset
    have nodup : (g.map u).Nodup := by
      apply List.pairwise_map.mpr
      have hnd : g.Nodup := List.Nodup.sublist List.filter_sublist
        (List.Nodup.sublist List.filter_sublist nd)
      exact List.Pairwise.imp_of_mem (fun hx hy hne e =>
        hne (inj _ _ (List.mem_filter.mp (sub hx)).1 (List.mem_filter.mp (sub hy)).1
          (List.mem_filter.mp (sub hx)).2 (List.mem_filter.mp (sub hy)).2 e)) hnd
    have le : g.length ≤ hits l (t ∘ r) := by
      rw [← List.length_map (f:=u)]
      apply nodup.length_le_of_subset
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨mem,hg⟩ := List.mem_filter.mp (sub hx)
      exact List.mem_filter.mpr ⟨closed x mem, by
        simp only [Function.comp_apply,agree x mem hg]
        exact (List.mem_filter.mp hx).2⟩
    have part := ((List.filter_append_perm good l).filter (t ∘ s)).length_eq
    rw [List.filter_append,List.length_append] at part
    unfold hits at *
    unfold g at le
    have small := List.length_filter_le (t ∘ s) (l.filter (fun x => !(good x)))
    omega
  have yes := lower test
  have no := lower (fun v => !(test v))
  have hr := (List.filter_append_perm (test ∘ r) l).length_eq
  have hs := (List.filter_append_perm (test ∘ s) l).length_eq
  simp only [List.length_append, hits, Function.comp_def] at *
  constructor <;> omega
end Counts

structure Uniform (F : Type) where
  coins : List (Coins F)
  nd : coins.Nodup
  support : ∀ c, c ∈ coins ↔ c.1.1.length = 47

def Reachable (u : Uniform F) (p : Public D F) (v : View D F) :=
  ∃ c ∈ u.coins, simulate p c = v

-- A flag may conservatively exclude more paths than necessary. No rank
-- condition on paths outside the flag and no independence across queries.
theorem jointFields (u : Uniform F) (p : Public D F) (w : Secret D F)
    (ok : View D F → Bool) (cert : ∀ v, Reachable u p v → ok v = true → Good p w v)
    (test : View D F → Bool) :
    Near (hits u.coins (test ∘ real p w)) (hits u.coins (test ∘ simulate p))
      (hits u.coins (fun c => !(ok (simulate p c)))) := by
  classical
  have ex (v : View D F) : ∃ s, Reachable u p v → ok v = true → Covers p w v s := by
    by_cases yes : Reachable u p v ∧ ok v = true
    · obtain ⟨s,h⟩ := (criterion p w v).2 (cert v yes.1 yes.2)
      exact ⟨s,fun _ _ => h⟩
    · exact ⟨fun _ => 0, fun hv h => (yes ⟨hv,h⟩).elim⟩
  let s := fun v => Classical.choose (ex v)
  have spec (v : View D F) : Reachable u p v → ok v = true → Covers p w v (s v) :=
    Classical.choose_spec (ex v)
  exact coverCount u.coins u.nd (transport p w s) (ok ∘ simulate p) (real p w) (simulate p)
    (fun c hc => (u.support _).2 ((validTransport p w s c).trans ((u.support c).1 hc)))
    (fun c mem hc => pathwise p w s c (spec _ ⟨c,mem,rfl⟩ hc))
    (fun c d mc md hc hd => injectiveOnGood p w s (spec _ ⟨c,mc,rfl⟩ hc) (spec _ ⟨d,md,rfl⟩ hd)) test

-- A sufficient, witness-independent condition. Freeze the public target and
-- its weights at the completed path. A pad-free combination of disclosed
-- rows may reveal a multiple of the public target. The simulator's offsets
-- must give the same multiple. The rows themselves may be dependent.
structure Claim (D F : Type) where
  weights : List (D × F)
  target : F

def OnlyTarget (p : Public D F) (v : View D F) (g : Claim D F) :=
  ∀ L : (Query D F → F) → F, Uses (responses p v) L →
    (∀ k x y, L (axpy k x y) = k*L x + L y) →
    (∀ r, L (matrix p r) = 0) →
    ∃ a : F, L Query.offset = a*g.target ∧
      ∀ x : D → F, L (fun q => signal p.mixer x q.row) = a*plain x g.weights

-- The compact correction ensures the target is independent of the shift.
def Opens (p : Public D F) (w : Secret D F) (v : View D F) (g : Claim D F) :=
  plain (w.payload (words (preimage p w v))) g.weights = g.target

omit [DecidableEq F] in
theorem anchorInvariant (p : Public D F) (g : Claim D F) (x : D → F) (r : Pads F) :
    dot (mix p.mixer x r) (extend p.mixer g.weights) = g.target ↔
    plain x g.weights = g.target := by rw [corrected]

theorem targetCriterion (p : Public D F) (w : Secret D F) (v : View D F)
    (g : Claim D F) (h : OnlyTarget p v g) (o : Opens p w v g) : Good p w v := by
  intro L uses lin vanish
  obtain ⟨a,ho,hs⟩ := h L uses lin vanish
  let x := w.payload (words (preimage p w v))
  have ex : plain x g.weights = g.target := o
  have eq : delta p w v =
      axpy 1 (fun q : Query D F => signal p.mixer x q.row) Query.offset := by
    funext q
    change signal p.mixer x q.row + q.offset = 1 * signal p.mixer x q.row + q.offset
    grind
  rw [eq,lin,hs,ho,ex];grind

-- Additional check at the layer boundary. Sumcheck mask corrections follow
-- the same recurrence as the announced fields, including the initial total.
structure Round (F : Type) where
  x : F
  c : F
  q : F
  padC : F
  padQ : F

def rounds (start : F) (coeff : Round F → F × F) (rs : List (Round F)) :=
  rs.foldl (fun s r => step s (coeff r).1 (coeff r).2 r.x) start

def clearPair (r : Round F) := (r.c,r.q)
def padPair (r : Round F) := (r.padC,r.padQ)
def publicPair (r : Round F) := (r.c+r.padC,r.q+r.padQ)

omit [DecidableEq F] in
theorem removeRoundPads (rs : List (Round F)) (s m : F) :
    rounds (s+m) publicPair rs + rounds m padPair rs = rounds s clearPair rs := by
  induction rs generalizing s m with
  | nil => simp only [rounds,List.foldl_nil];grind
  | cons r rs ih =>
    have e : step (s+m) (r.c+r.padC) (r.q+r.padQ) r.x =
        step s r.c r.q r.x + step m r.padC r.padQ r.x := by unfold step;grind
    simp only [rounds,List.foldl_cons,publicPair,padPair,clearPair,e]
    exact ih _ _

-- Four checks from State::product, at their actual affine evaluations. The
-- two dependent entries of the triples are products, never fresh randomness.
def layerChecks (z a b aa bb t X Y d e k₀ k₁ k₂ k₃ : F) :=
  k₀ * check a b (a*b) X Y z + k₁ * (d + (a+t*aa)) + k₂ * (e + (b+bb))
    + k₃ * comparePads aa bb (a*b) (aa*bb) t d e

-- At the entry to the inherited reduction, adding this layer's mask form
-- to its public announcement gives exactly the intended clear contribution.
-- This is for a completed honest exchange. A zero tau abort is separate.
omit [DecidableEq F] in
theorem layerHandoff (rs : List (Round F)) (s m a b aa bb t U V rho k₀ k₁ k₂ k₃ : F)
    (honest : rounds s clearPair rs = U*V) :
    let z := rounds (s+m) publicPair rs + rounds m padPair rs
    let X := U+a
    let Y := V+b
    let d := a+t*aa
    let e := b+bb
    (s+m) + rho*X + rho*rho*Y + (m + rho*a + rho*rho*b) +
      layerChecks z a b aa bb t X Y d e k₀ k₁ k₂ k₃ = s + rho*U + rho*rho*V := by
  have h := residuals a b (a*b) aa bb (aa*bb) t U V (U*V)
  dsimp only
  rw [removeRoundPads,honest]
  unfold layerChecks
  rw [h.1,h.2];grind

-- A concrete sufficient certificate for a completed BEEP path. Reserve
-- one final-message coordinate with nonzero public weight. After freezing
-- challenges, all earlier batch and fold updates are linear in the initial
-- target and disclosed fields. The final dot-product identity can therefore
-- determine that coordinate from the target and free rows. Include both
-- pins and the transmitted query coordinates in the free set. Omitted
-- final lanes are reconstructed by the public postprocessor.
section Pivot
omit [DecidableEq F] [IsCharP F 2] in
theorem offsetChoice (a b : F) (nz : a ≠ 0) : a * (a⁻¹*b) = b := by
  have := Field.inv_mul_cancel nz
  grind

-- This condition uses one simultaneous row map for all the free responses.
-- It is stronger than the image criterion, and does not follow from counting
-- the responses. The identity must hold for every payload and pad vector.
theorem finalCoordinate (p : Public D F) (w : Secret D F) (v : View D F) (g : Claim D F)
    (o : Opens p w v g)
    (free : List (Query D F)) (q : Query D F) (a b : F) (nz : a ≠ 0)
    (all : ∀ i ∈ responses p v, i = q ∨ i ∈ free)
    (indep : ∀ y : Query D F → F, ∃ r, ∀ i ∈ free, matrix p r i = y i)
    (rhs : (Query D F → F) → F) (uses : Uses free rhs)
    (eqn : ∀ (x : D → F) (r : Pads F),
      let y := fun i : Query D F => dot (mix p.mixer x r) i.row
      a*y q = b*plain x g.weights + rhs y)
    (offset : q.offset = a⁻¹*(b*g.target + rhs Query.offset)) : Good p w v := by
  obtain ⟨r,h⟩ := indep (delta p w v)
  let x := w.payload (words (preimage p w v))
  let y := fun i : Query D F => dot (mix p.mixer x r) i.row
  have decomp (i : Query D F) : y i = matrix p r i + signal p.mixer x i.row := by
    have sp := split p.mixer x r (fun _ => 0) i.row
    have ez : add r (fun _ => 0) = r := by funext j; simp only [add];grind
    have h0 : noise p.mixer (fun _ => 0) i.row = 0 := by
      have z : mix p.mixer (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
        funext j; cases j <;> simp only [mix] <;> grind
      unfold noise;rw [z]
      induction i.row with
      | nil => rfl
      | cons a l ih => cases a; simp only [dot,ih];grind
    rw [ez,h0] at sp
    change dot (mix p.mixer x r) i.row = noise p.mixer r i.row + signal p.mixer x i.row
    grind
  have matchFree (i) (hi : i ∈ free) : y i = i.offset := by
    rw [decomp,h i hi]
    change signal p.mixer x i.row + i.offset + signal p.mixer x i.row = _
    grind
  have pivot : y q = q.offset := by
    have key : a * y q = b * plain x g.weights + rhs y := eqn x r
    have ex : plain x g.weights = g.target := o
    rw [ex,uses y Query.offset matchFree] at key
    rw [offset,← key]
    have := Field.inv_mul_cancel nz
    grind
  apply (criterion p w v).1
  refine ⟨r,?_⟩
  intro i mem
  rcases all i mem with e|e
  · subst i
    rw [decomp] at pivot
    change matrix p r q = signal p.mixer x q.row + q.offset
    grind
  · exact h i e
end Pivot

-- Tie the sacrifice messages in the joint experiment to the affine check.
-- The honest fold hypothesis and the correspondence between the clear-message
-- stream and the sumcheck are explicit. They are separate from hiding.
theorem recoveredLayer (p : Public D F) (w : Secret D F) (v : View D F)
    (rs : List (Round F)) (s U V rho k₀ k₁ k₂ k₃ : F)
    (valid : v.msg.1.length = 47) (completed : p.tau v.pins v.msg.1 ≠ 0)
    (honest : rounds s clearPair rs = U*V)
    (stream :
      let pad := (preimage p w v).1
      (v.msg.1[0]?.getD 0 = s + pad[0]?.getD 0) ∧
      (v.msg.1[45]?.getD 0 = U + pad[45]?.getD 0) ∧
      (v.msg.1[46]?.getD 0 = V + pad[46]?.getD 0)) :
    let t := p.tau v.pins v.msg.1
    let r := preimage p w v
    let m := r.1[0]?.getD 0
    let a := r.1[45]?.getD 0
    let b := r.1[46]?.getD 0
    let S := v.msg.1[0]?.getD 0
    let X := v.msg.1[45]?.getD 0
    let Y := v.msg.1[46]?.getD 0
    let z := rounds S publicPair rs + rounds m padPair rs
    (words r).length = 51 ∧
    S + rho*X + rho*rho*Y + (m + rho*a + rho*rho*b) +
      layerChecks z a b r.2.1 r.2.2 t X Y v.msg.2.1 v.msg.2.2 k₀ k₁ k₂ k₃ =
      s + rho*U + rho*rho*V := by
  let r := preimage p w v
  have msg : send (w.clear v.pins) (p.tau v.pins) r = v.msg := (bijection _ _ _).2
  have e := congrArg Prod.fst msg
  have h := congrArg Prod.snd msg
  simp only [send] at e h
  rw [e,unitTau,ite_eq_right completed] at h
  dsimp only
  refine ⟨wordsLength _ ((sameLength _ _ _).2.trans valid),?_⟩
  obtain ⟨hs,hx,hy⟩ := stream
  rw [hs,hx,hy,← congrArg Prod.fst h,← congrArg Prod.snd h]
  exact layerHandoff rs s _ _ _ r.2.1 r.2.2 _ U V rho k₀ k₁ k₂ k₃ honest
#print axioms recoveredLayer

-- E is a public simulator's external random tape (which can include an
-- ideal oracle). It must be independent of the layer tape and compact pads.
-- Choices depending on the two pins or on later answers belong inside the
-- public strategy. A postprocessor can reconstruct paths, nonces and aborts
-- only to the extent justified by the external hybrids below.
structure Surrounding (E D F T : Type) where
  setup : E → Public D F
  finish : E → View D F → T
  claim : E → View D F → Claim D F
  good : E → View D F → Bool

variable {E T : Type}
def across (es : List E) (f : E → Nat) := (es.map f).sum

theorem aggregate (es : List E) (a b loss : E → Nat)
    (h : ∀ e, Near (a e) (b e) (loss e)) :
    Near (across es a) (across es b) (across es loss) := by
  induction es with
  | nil => simp [across,Near]
  | cons e es ih =>
    have he := h e
    simp only [across,List.map_cons,List.sum_cons,Near] at he ih ⊢
    omega

def runPublic (u : Uniform F) (es : List E) (env : Surrounding E D F T)
    (test : T → Bool) :=
  across es fun e =>
    hits u.coins (test ∘ env.finish e ∘ observe (env.setup e) ∘ simulate (env.setup e))

def hybrid (u : Uniform F) (es : List E) (env : Surrounding E D F T)
    (w : E → Secret D F) (test : T → Bool) :=
  across es fun e =>
    hits u.coins (test ∘ env.finish e ∘ observe (env.setup e) ∘ real (env.setup e) (w e))

def badPaths (u : Uniform F) (es : List E) (env : Surrounding E D F T) :=
  across es fun e =>
    hits u.coins fun c => !(env.good e (simulate (env.setup e) c))

-- Both tests use the same external tape distribution. The simulator, its
-- path flag and its loss contain no witness argument.
theorem adaptive (u : Uniform F) (es : List E) (env : Surrounding E D F T)
    (w : E → Secret D F)
    (ok : ∀ e v, Reachable u (env.setup e) v → env.good e v = true →
      Good (env.setup e) (w e) v) (test : T → Bool) :
    Near (hybrid u es env w test) (runPublic u es env test) (badPaths u es env) := by
  apply aggregate
  intro e
  exact jointFields u (env.setup e) (w e) (env.good e) (ok e)
    (test ∘ env.finish e ∘ observe (env.setup e))

-- Count inequalities use a common denominator |es| * |u.coins|. Equally
-- likely tapes can be repeated to clear other finite denominators.
-- The two leftmost games are supplied by the surrounding protocol:
-- actual uses real commitments, authIdeal idealizes the salted roots/paths.
-- The next hop must account for all other transcript components, including
-- ring switching, oracle programming and any abort or retry behaviour.
-- Neither hop nor the probability of incompatible paths is proved here.
theorem jointBound (u : Uniform F) (es : List E) (env : Surrounding E D F T)
    (w : E → Secret D F) (test : T → Bool)
    (actual authIdeal authLoss restLoss : Nat)
    (auth : Near actual authIdeal authLoss)
    (rest : Near authIdeal (hybrid u es env w test) restLoss)
    (rows : ∀ e v, Reachable u (env.setup e) v → env.good e v = true →
      OnlyTarget (env.setup e) v (env.claim e v))
    (opening : ∀ e v, Reachable u (env.setup e) v → env.good e v = true →
      Opens (env.setup e) (w e) v (env.claim e v)) :
    Near actual (runPublic u es env test) (authLoss + restLoss + badPaths u es env) := by
  have h := adaptive u es env w (fun e v reachable hv =>
    targetCriterion _ _ _ _ (rows e v reachable hv) (opening e v reachable hv)) test
  unfold Near at *
  omega

-- This list specifies a distribution. Sampling requires a single external
-- tape, one fresh layer tape and one fresh compact pad vector, not enumeration.
def simulator (u : Uniform F) (es : List E) (env : Surrounding E D F T) : List T :=
  es.flatMap fun e => u.coins.map
    (env.finish e ∘ observe (env.setup e) ∘ simulate (env.setup e))

omit [IsCharP F 2] in
theorem simSize (u : Uniform F) (es : List E) (env : Surrounding E D F T) :
    (simulator u es env).length = es.length * u.coins.length := by
  induction es with
  | nil => simp [simulator]
  | cons a l ih =>
    simp only [simulator,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul] at *
    omega

omit [IsCharP F 2] in
theorem simHits (u : Uniform F) (es : List E) (env : Surrounding E D F T)
    (test : T → Bool) : hits (simulator u es env) test = runPublic u es env test := by
  induction es with
  | nil => rfl
  | cons a l ih =>
    simp only [simulator,runPublic,across,hits,List.flatMap_cons,List.filter_append,
      List.length_append,List.filter_map,List.length_map,List.map_cons,List.sum_cons,
      Function.comp_def] at *
    rw [ih]

-- Fix the public statement. W indexes all of its valid witnesses.
-- The simulated distribution is the same for every w. The two surrounding
-- games use explicit finite distributions on the same denominator. In a
-- computational application the two hybrid premises must instead be supplied
-- for the chosen class of efficient distinguishers.
theorem conditionalZK {W : Type} (u : Uniform F) (es : List E)
    (env : Surrounding E D F T) (secret : W → E → Secret D F)
    (actual ideal : W → List T) (authLoss restLoss : Nat)
    (nonempty : 0 < es.length * u.coins.length)
    (sizes : ∀ w, (actual w).length = es.length * u.coins.length ∧
      (ideal w).length = es.length * u.coins.length)
    (auth : ∀ w test, Near (hits (actual w) test) (hits (ideal w) test) authLoss)
    (rest : ∀ w test, Near (hits (ideal w) test) (hybrid u es env (secret w) test) restLoss)
    (cert : ∀ w e v, Reachable u (env.setup e) v → env.good e v = true →
      Good (env.setup e) (secret w e) v) :
    0 < (simulator u es env).length ∧
    ∀ w, (simulator u es env).length = (actual w).length ∧
      ∀ test, Near (hits (actual w) test) (hits (simulator u es env) test)
        (authLoss + restLoss + badPaths u es env) := by
  refine ⟨by rw [simSize]; exact nonempty,?_⟩
  intro w
  refine ⟨(simSize u es env).trans (sizes w).1.symm,?_⟩
  intro test
  rw [simHits]
  have a := auth w test
  have b := rest w test
  have c := adaptive u es env (secret w) (cert w) test
  unfold Near at *
  omega

#print axioms corrected
#print axioms layerHandoff
#print axioms criterion
#print axioms pathwise
#print axioms finalCoordinate
#print axioms jointFields
#print axioms adaptive
#print axioms jointBound
#print axioms conditionalZK
end Layer.Joint
