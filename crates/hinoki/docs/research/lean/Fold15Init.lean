/-
Fold15Init • standalone Lean 4.24.0 • Std only • imports Fold15Chain, OracleRounds
Run LEAN_PATH=<dir of the compiled modules> lean -DwarningAsError=true Fold15Init.lean

What a false opening claim implies about the first state of the opening.

The protocol. `Policy::bind` evaluates the committed message at two
binding points. `Policy::binding_points` draws them from a transcript of
its own (domain "Halo2 BEEP witness binding v1") that has absorbed the
root, the policy's frame, the occupied words and the masking seed, and
nothing else: no weights, no target, no nonce. `binding_weights` makes the
row of a point `z` with `interleaved_evaluation_weights(basis, packed_log,
lanes_log, z)`, the sixteen-lane form: entry `i` is `z^(i % 16)` times the
novel-basis entry `i / 16` at `z^16`. In the model that is
`scalar N bind 16 z`, here `bindRow`. The two values go in the proof header
(`Binding.values`) and the outer transcript absorbs them before the
circuit's first challenge. `prove_or_verify` then batches the statement's
equation `(weights, target)` with the two equations `(bindRow z_i, v_i)`
under three weights; `Fold15Chain.InitDoomed` is the state before that
batch.

Proved here.

* `separates`. Two different messages of `N = 6384 * lanes` coefficients,
  `N ≤ 2^17`, have binding values that differ as a nonzero polynomial of
  degree below 2^17 in the point (`Fold15.scalarPoly`).
* `bindMass`, `bindMass2`. For a list `cs` of messages fixed before the
  points, the blocks of `b` points at which two different members have the
  same values are at most `|cs|^2 (2^17)^b`. With the two points of the
  Rust and a list of at most `L` messages that is at most `2^-196` of all
  blocks. `L` is 6340 at the fixture and 6233 at the 5×5 key's size; both
  give `|cs|^2 2^34 < 2^60`. `Security::binding_samples` asks for
  `128 + 2 ceil(log2 L)` bits, 154, from points worth `128 - 17` each.
* `bindUnique`, `committedUnique`. Outside that exception, the members of
  the list consistent with a given pair of values are one message at most,
  whatever values the prover sends and whenever it chooses them.
* `bindBadSub`. The exception of a list covers every list inside it. The
  messages within the agreement of a word that the root fixes on some rows
  only (`Fold15Erasures`) are inside the list of any completion, so their
  uniqueness needs no second exception.
* `FalseClaim`, `initOfFalse`. The statement proved false: some member of
  the list consistent with the binding values has an inner product with
  the weights that is not the target, or no member is consistent. Outside
  the binding exception that gives `Fold15Chain.InitDoomed` for the three
  equations of the Rust (`bindEqs`).
* `openingFromClaim`. One interactive statement from the committed rows to
  the end of the first level's folds: the tapes are the two binding points
  and then those of `Fold15Chain.openingLevel`; the values, the weights,
  the target and every later reply are any functions of the binding points
  and of what precedes them. If the claim is false at every block of
  points, the tapes the prover wins are at most `2^-196` for the binding
  points plus `1/q + 4 (2^-250 + 2/q)`.
* `bindPoint`, `bindOracle`, `bindSound`. The binding points as an oracle
  point of `OracleRounds`: the point is the commitment, the answer the
  block of two field elements, the error the exception, with fraction
  `1 / 2^196` in the form `oracleCost` and `oracleMax` take. An adversary
  with `T` asks meets an exception on at most `T / 2^196` of the tapes.
  There is no work check on this point, and none is needed.

Timing. The exception `bindBad` is a function of the list and the points
alone. It reads neither the values nor the weights nor the target. So the
uniqueness holds for weights fixed before the points and for weights fixed
after them, and for all weights at once: in Hinoki the weights come from
reductions that run after the binding is absorbed, and `openingFromClaim`
lets them depend on the points. What must be fixed before the points is
the list, that is the committed rows.

Assumed, not proved.

* The root fixes the rows. The list is that of a total word `rows`. For a
  root that fixes some rows only, `Fold15Erasures.Extracts` is the
  hypothesis and `bindBadSub` carries the uniqueness over; a masked
  `InitDoomed` does not exist in `Fold15Chain`, so `initOfFalse` and
  `openingFromClaim` are for the total word.
* The binding transcript is a fresh oracle point: its two field elements
  are uniform and independent of the rows, given the root.
* That the model's `bindRow` is the Rust's row. The normalizers `bind` are
  any thirteen nonzero constants here.
* What the outer protocol does with the committed message. The earlier
  reductions make claims about one message; this file shows that the root
  and the binding values name one message at most, and nothing about how
  those reductions use it.
-/
import Fold15Chain
import OracleRounds

namespace Fold15Init
open Fold15 Adaptive AgreementLoss Fold15Rounds Fold15Chain

section Counting
variable {S T X Y : Type}

/-- A block that is bad for some pair is counted once for each. -/
theorem anyUnion (ss : List S) (ts : List T) (c : S → T → Bool) :
    sumN ss (fun s => bit (ts.any (c s))) ≤
      sumN ts (fun t => sumN ss (fun s => bit (c s t))) := by
  rw [swapN]
  apply leN
  intro s _
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change bit ((t::ts).any (c s)) ≤ bit (c s t) + sumN ts _
    cases e : c s t <;> simp [bit,e] at * <;> omega

theorem pairMem (xs : List X) (ys : List Y) (p : X × Y)
    (h : p ∈ pairs xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  unfold pairs at h
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact ⟨hx,hy⟩

/-- A point of the first list has its value beside it in the pairing. -/
theorem zipLeft (s : List X) (vals : List Y) (len : s.length = vals.length)
    (z : X) (hz : z ∈ s) : ∃ v, (z,v) ∈ s.zip vals := by
  induction s generalizing vals with
  | nil => simp at hz
  | cons x s ih =>
    cases vals with
    | nil => simp at len
    | cons y ys =>
      rcases List.mem_cons.mp hz with rfl|h
      · exact ⟨y,by simp⟩
      · obtain ⟨v,hv⟩ := ih ys (by simpa using len) h
        exact ⟨v,by simp [hv]⟩

/-- An exception of the first coordinate and a bound on each fibre. -/
theorem twoTerms (A D Nn Tn f f0 f1 : Nat) (cover : f ≤ f0 + f1)
    (c0 : A * f0 ≤ 1 * Tn) (c1 : D * f1 ≤ Nn * Tn) :
    A * D * f ≤ (D + A * Nn) * Tn := by
  have h1 : A * D * f ≤ A * D * (f0 + f1) := Nat.mul_le_mul_left _ cover
  have h2 : A * D * (f0 + f1) = D * (A * f0) + A * (D * f1) := by
    rw [Nat.mul_add,Nat.mul_assoc A D f0,Nat.mul_assoc A D f1,Nat.mul_left_comm A D f0]
  have h3 : (D + A * Nn) * Tn = D * (1 * Tn) + A * (Nn * Tn) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [h3]
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_left D c0) (Nat.mul_le_mul_left A c1))
end Counting

section Binding
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N lanes : Nat) (bind : List K)

/-- The row of the binding point `z`: `interleaved_evaluation_weights` of
the Rust, with `lanes` the lanes of a first-tree row. -/
def bindRow (z : K) : Fin N → K := scalar N bind lanes z

/-- The binding value of the message `u` at the point `z`. -/
def bv (u : Fin N → K) (z : K) : K := dot u (bindRow N lanes bind z) (List.finRange N)

/-- Two different messages have the same value at every point of `s`. -/
noncomputable def bindClash (s : List K) (p : (Fin N → K) × (Fin N → K)) : Bool := by
  classical
  exact decide (p.1 ≠ p.2) &&
    s.all (fun z => decide (bv N lanes bind p.1 z - bv N lanes bind p.2 z = 0))

/-- The points `s` fail to tell two members of the list apart. A function
of the list and the points alone. -/
noncomputable def bindBad (cs : List (Fin N → K)) (s : List K) : Bool :=
  (pairs cs cs).any (bindClash N lanes bind s)

/-- The values of two different messages differ as a nonzero polynomial of
degree below 2^17 in the point. -/
def Separates : Prop :=
  ∀ u v : Fin N → K, u ≠ v →
    Deg 131071 (fun z => bv N lanes bind u z - bv N lanes bind v z) ∧
      ∃ z, bv N lanes bind u z - bv N lanes bind v z ≠ 0

/-- For messages of 6384 coefficients a lane that fit 2^17 words, the base
file's `scalarPoly` gives the separation. The Rust has sixteen lanes. -/
theorem separates (size : N = 6384*lanes) (pos : 0 < lanes) (fits : N ≤ 131072)
    (nb : ∀ c ∈ bind, c ≠ 0) (depth : bind.length = 13)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) : Separates N lanes bind := by
  intro u v ne
  exact scalarPoly N lanes 131071 bind nb pos
    (by
      intro i hi
      rw [depth]
      have lt : i / lanes < 6384 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
      omega)
    (by omega) (by decide) dom nd sz u v ne

theorem perPair (b : Nat) (dom : List K) (nd : dom.Nodup) (poly : Separates N lanes bind)
    (p : (Fin N → K) × (Fin N → K)) :
    sumN (tuples dom b) (fun s => bit (bindClash N lanes bind s p)) ≤ (2^17)^b := by
  classical
  rw [countFilter]
  by_cases e : p.1 = p.2
  · have nil : (tuples dom b).filter (fun _ => false) = [] := by
      simp [List.eq_nil_iff_forall_not_mem]
    simp [bindClash,e,nil]
  obtain ⟨degree,nz⟩ := poly _ _ e
  let t := fun z => decide (bv N lanes bind p.1 z - bv N lanes bind p.2 z = 0)
  have h : (fun s => bindClash N lanes bind s p) = (fun s : List K => s.all t) := by
    funext s
    simp [bindClash,e,t]
  rw [h,tupleFilter,tupleSize]
  have r := rootCount _ _ degree nz _ (nd.filter t)
    (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)
  exact Nat.pow_le_pow_left (Nat.le_trans r (by decide)) _

/-- Few blocks of `b` binding points leave two members of a list of
`cs.length` messages with the same values. -/
theorem bindMass (b : Nat) (dom : List K) (nd : dom.Nodup) (poly : Separates N lanes bind)
    (cs : List (Fin N → K)) :
    sumN (tuples dom b) (fun s => bit (bindBad N lanes bind cs s)) ≤
      cs.length * cs.length * (2^17)^b := by
  have u := anyUnion (tuples dom b) (pairs cs cs) (fun s p => bindClash N lanes bind s p)
  have c := capN (pairs cs cs)
    (fun p => sumN (tuples dom b) (fun s => bit (bindClash N lanes bind s p))) ((2^17)^b)
    (fun p _ => perPair N lanes bind b dom nd poly p)
  rw [pairSize] at c
  exact Nat.le_trans u c

/-- With the two binding points of the Rust and a list of at most `L`
messages the exceptional blocks are at most 2^-196 of all blocks. -/
theorem bindMass2 (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (poly : Separates N lanes bind) (cs : List (Fin N → K)) (cap : cs.length ≤ L) :
    2^196 * ((tuples dom 2).filter (bindBad N lanes bind cs)).length ≤
      1 * (tuples dom 2).length := by
  rw [← countFilter,tupleSize,sz,Nat.one_mul]
  have m := bindMass N lanes bind 2 dom nd poly cs
  have c : cs.length * cs.length * (2^17)^2 ≤ L * L * (2^17)^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul cap cap)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans m c)) (by decide)

/-- Outside the exception, the values at the points name one member. -/
theorem bindUnique (cs : List (Fin N → K)) (s : List K)
    (good : bindBad N lanes bind cs s = false)
    (u v : Fin N → K) (hu : u ∈ cs) (hv : v ∈ cs)
    (eq : ∀ z ∈ s, bv N lanes bind u z = bv N lanes bind v z) : u = v := by
  classical
  apply Classical.byContradiction
  intro ne
  have c : bindClash N lanes bind s (u,v) = true := by
    rw [bindClash,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨ne,?_⟩
    intro z hz
    rw [decide_eq_true_eq,eq z hz]
    grind
  have ok : bindBad N lanes bind cs s = true :=
    List.any_eq_true.mpr ⟨(u,v),paired _ _ hu hv,c⟩
  simp [good] at ok

omit [IsCharP K 2] in
/-- The exception of a list covers every list inside it. -/
theorem bindBadSub (cs cs' : List (Fin N → K)) (sub : ∀ u ∈ cs', u ∈ cs) (s : List K)
    (bad : bindBad N lanes bind cs' s = true) : bindBad N lanes bind cs s = true := by
  obtain ⟨p,hp,c⟩ := List.any_eq_true.mp bad
  have m := pairMem cs' cs' p hp
  exact List.any_eq_true.mpr ⟨p,paired _ _ (sub _ m.1) (sub _ m.2),c⟩

#print axioms separates
#print axioms bindMass2
#print axioms bindUnique
#print axioms bindBadSub
end Binding

section Claim
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N W lanes : Nat) (code bind rs : List K) (rows : K → Fin W → K)
  (messages : List (Fin N → K))

/-- The message `u` has the claimed value at each binding point. -/
def Consistent (s vals : List K) (u : Fin N → K) : Prop :=
  ∀ p ∈ s.zip vals, bv N lanes bind u p.1 = p.2

/-- The equations of the opening's first batch: the statement's weights
with its target, then each binding row with its claimed value. -/
def bindEqs (W0 : Fin N → K) (target : K) (s vals : List K) : List (Equation (Fin N) K) :=
  (W0,target) :: (s.zip vals).map (fun p => (bindRow N lanes bind p.1,p.2))

omit [IsCharP K 2] in
theorem bindEqsLen (W0 : Fin N → K) (target : K) (s vals : List K)
    (ls : s.length = 2) (lv : vals.length = 2) :
    (bindEqs N lanes bind W0 target s vals).length = 3 := by
  simp [bindEqs,List.length_zip,ls,lv]

/-- The opening's claim is false: a member of the list that the binding
values are consistent with has an inner product with the weights that is
not the target, or the values are consistent with no member. -/
def FalseClaim (cs : List (Fin N → K)) (W0 : Fin N → K) (target : K)
    (s vals : List K) : Prop :=
  (∃ u ∈ cs, Consistent N lanes bind s vals u ∧ dot u W0 (List.finRange N) ≠ target) ∨
    ∀ u ∈ cs, ¬ Consistent N lanes bind s vals u

/-- Outside the exception the root and the binding values name one
message of the list at most. -/
theorem committedUnique (cs : List (Fin N → K)) (s vals : List K)
    (len : s.length = vals.length) (good : bindBad N lanes bind cs s = false)
    (u v : Fin N → K) (hu : u ∈ cs) (hv : v ∈ cs)
    (cu : Consistent N lanes bind s vals u) (cv : Consistent N lanes bind s vals v) :
    u = v := by
  apply bindUnique N lanes bind cs s good u v hu hv
  intro z hz
  obtain ⟨w,hw⟩ := zipLeft s vals len z hz
  rw [cu _ hw,cv _ hw]

/-- A false claim about the committed message leaves the opening doomed
before its first batch, when the binding points separate the list of the
committed rows. The weights and the target may be chosen after the
points: the exception does not read them. -/
theorem initOfFalse (full : ∀ u, u ∈ messages) (W0 : Fin N → K) (target : K)
    (s vals : List K) (len : s.length = vals.length)
    (good : bindBad N lanes bind (initList N W code rs rows messages) s = false)
    (wrong : FalseClaim N lanes bind (initList N W code rs rows messages) W0 target s vals) :
    InitDoomed N W code rs rows (bindEqs N lanes bind W0 target s vals) := by
  intro ⟨u,eqs,ag⟩
  have hu : u ∈ initList N W code rs rows messages :=
    List.mem_filter.mpr ⟨full u,_root_.decide_eq_true ag⟩
  have cu : Consistent N lanes bind s vals u := by
    intro p hp
    exact eqs (bindRow N lanes bind p.1,p.2)
      (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have claim : dot u W0 (List.finRange N) = target :=
    eqs (W0,target) (by simp [bindEqs])
  rcases wrong with ⟨v,hv,cv,ne⟩|none
  · have e := committedUnique N lanes bind _ s vals len good u v hu hv cu cv
    rw [e] at claim
    exact ne claim
  · exact none u hu cu

#print axioms committedUnique
#print axioms initOfFalse
end Claim

section Opening
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {U : Type}
variable (code bind dom rs deep0 deep1 deep2 deep3 : List K)
  (msgs16 : List (Fin (2*(2*(2*(2*6384)))) → K))
  (msgs0 : List (Fin (2*(2*(2*6384))) → K)) (msgs1 : List (Fin (2*(2*6384)) → K))
  (msgs2 : List (Fin (2*6384) → K)) (msgs3 : List (Fin 6384 → K))
  (work : List U) (pass1 pass2 : U → Bool)
  (rows : K → Fin (2*(2*(2*(2*1)))) → K)
  (vals : List K → List K) (W0 : List K → Fin (2*(2*(2*(2*6384)))) → K) (target : List K → K)
  (P0 : List K → U × List K → List K → Reply K)
  (P1 : List K → U × List K → Tape U K → List K → Reply K)
  (P2 : List K → U × List K → Tape U K → Tape U K → List K → Reply K)
  (P3 : List K → U × List K → Tape U K → Tape U K → Tape U K → List K → Reply K)

/-- The opening's first level is won on the tape that follows the binding
points `t.1`, with the values, weights, target and replies chosen for
those points. -/
noncomputable def claimWin
    (t : List K × (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K) : Bool :=
  openingWin code rs deep0 deep1 deep2 deep3 pass1 pass2 rows
    (bindEqs (2*(2*(2*(2*6384)))) 16 bind (W0 t.1) (target t.1) t.1 (vals t.1))
    (P0 t.1) (P1 t.1) (P2 t.1) (P3 t.1) t.2

/-- The first level of the opening from the committed rows and a false
claim.

A tape is the two binding points, then a work word with three batch
weights, then the twelve messages of the four folds. The rows are fixed
before the tape. The binding values, the statement's weights and target,
and every reply of the prover are any functions of the binding points and
of what precedes them. If at every block of binding points the claim is
false for the list of the committed rows, the tapes on which all nine work
checks pass and the state after the last fold's weights is not doomed are
at most `2^-196` for the binding points, plus `1/q` for the batch, plus
four times `2^-250 + 1/q + 1/q` for the folds. -/
theorem openingFromClaim
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^49) (gate2 : (work.filter pass2).length ≤ 2^51)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (nb : ∀ c ∈ bind, c ≠ 0) (depthb : bind.length = 13)
    (len0 : deep0.length = 13) (len1 : deep1.length = 15) (len2 : deep2.length = 14)
    (len3 : deep3.length = 13)
    (np0 : ∀ c ∈ deep0, c ≠ 0) (np1 : ∀ c ∈ deep1, c ≠ 0) (np2 : ∀ c ∈ deep2, c ≠ 0)
    (np3 : ∀ c ∈ deep3, c ≠ 0)
    (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (uniq16 : msgs16.Nodup) (full16 : ∀ u, u ∈ msgs16)
    (uniq0 : msgs0.Nodup) (full0 : ∀ u, u ∈ msgs0) (uniq1 : msgs1.Nodup) (full1 : ∀ u, u ∈ msgs1)
    (uniq2 : msgs2.Nodup) (full2 : ∀ u, u ∈ msgs2) (uniq3 : msgs3.Nodup) (full3 : ∀ u, u ∈ msgs3)
    (nr : rs.length = n) (dr : rs.Nodup)
    (lv : ∀ s, (vals s).length = 2)
    (wrong : ∀ s ∈ tuples dom 2,
      FalseClaim (2*(2*(2*(2*6384)))) 16 bind
        (initList (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows msgs16)
        (W0 s) (target s) s (vals s)) :
    let tapes := pairs (tuples dom 2) (pairs (pairs work (tuples dom 3)) (levelTapes dom work))
    2^196 * (2^250 * q * q) * (tapes.filter
      (claimWin code bind rs deep0 deep1 deep2 deep3 pass1 pass2 rows vals W0 target
        P0 P1 P2 P3)).length ≤
      (2^250 * q * q + 2^196 * (2^250 * q +
       ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
        (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q)))) * tapes.length := by
  intro tapes
  let S : List (List K) := tuples dom 2
  let Y : List ((U × List K) × Tape U K × Tape U K × Tape U K × Tape U K) :=
    pairs (pairs work (tuples dom 3)) (levelTapes dom work)
  let cs := initList (2*(2*(2*(2*6384)))) (2*(2*(2*(2*1)))) code rs rows msgs16
  let win := claimWin code bind rs deep0 deep1 deep2 deep3 pass1 pass2 rows vals W0 target
    P0 P1 P2 P3
  let I0 : List K × (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => bindBad (2*(2*(2*(2*6384)))) 16 bind cs t.1
  let I1 : List K × (U × List K) × Tape U K × Tape U K × Tape U K × Tape U K → Bool :=
    fun t => !bindBad (2*(2*(2*(2*6384)))) 16 bind cs t.1 && win t
  have cover := filterOr2 tapes win I0 I1 (by
    intro t _ ht
    cases e : bindBad (2*(2*(2*(2*6384)))) 16 bind cs t.1
    · exact .inr (by simp [I1,e,ht])
    · exact .inl (by simp [I0,e]))
  have cap : cs.length ≤ L :=
    initCap _ _ code dom rs rows msgs16 (by decide) (by decide) nc depth nd sz uniq16 nr dr
  have poly : Separates (2*(2*(2*(2*6384)))) 16 bind :=
    separates _ 16 bind (by decide) (by decide) (by decide) nb depthb dom nd sz
  have c0 : 2^196 * (tapes.filter I0).length ≤ 1 * tapes.length :=
    capLeft S Y (bindBad (2*(2*(2*(2*6384)))) 16 bind cs) (2^196) 1
      (bindMass2 _ 16 bind dom nd sz poly cs cap)
  have c1 : (2^250 * q * q) * (tapes.filter I1).length ≤
      (2^250 * q +
       ((q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q) +
        (q * q + 2^250 * q + 2^250 * q) + (q * q + 2^250 * q + 2^250 * q))) * tapes.length := by
    apply capFibre S Y I1
    intro s hs
    apply gated Y (bindBad (2*(2*(2*(2*6384)))) 16 bind cs s) (fun y => win (s,y))
    intro good
    have ls : s.length = 2 := tupleLen dom 2 s hs
    exact openingLevel code dom rs deep0 deep1 deep2 deep3 msgs16 msgs0 msgs1 msgs2 msgs3
      work pass1 pass2 rows
      (bindEqs (2*(2*(2*(2*6384)))) 16 bind (W0 s) (target s) s (vals s))
      (P0 s) (P1 s) (P2 s) (P3 s) word gate1 gate2 nc depth len0 len1 len2 len3
      np0 np1 np2 np3 nd sz all uniq16 full16 uniq0 full0 uniq1 full1 uniq2 full2 uniq3 full3
      nr dr (bindEqsLen _ 16 bind (W0 s) (target s) s (vals s) ls (lv s))
      (initOfFalse _ _ 16 code bind rs rows msgs16 full16 (W0 s) (target s) s (vals s)
        (by rw [ls,lv s]) good (wrong s hs))
  exact twoTerms (2^196) (2^250 * q * q) _ tapes.length _ _ _ cover c0 c1
#print axioms openingFromClaim
end Opening

section Oracle
open Lean.Grind OracleRounds
variable {K : Type} [Field K] [IsCharP K 2]

/-- What the binding transcript has absorbed, as far as the model reads
it: the code, the binding normalizers, the row points, the committed rows
and the message universe. -/
structure Commit (K : Type) (N W : Nat) where
  code : List K
  bind : List K
  rs : List K
  rows : K → Fin W → K
  messages : List (Fin N → K)

/-- The commitment has the geometry the bounds are proved for. -/
def Commit.valid {N W : Nat} (c : Commit K N W) : Prop :=
  N = 6384*W ∧ 0 < W ∧ N ≤ 131072 ∧ (∀ x ∈ c.code, x ≠ 0) ∧ c.code.length = 13 ∧
    (∀ x ∈ c.bind, x ≠ 0) ∧ c.bind.length = 13 ∧ c.messages.Nodup ∧
    c.rs.length = n ∧ c.rs.Nodup

/-- The list the commitment fixes. -/
noncomputable def Commit.list {N W : Nat} (c : Commit K N W) : List (Fin N → K) :=
  initList N W c.code c.rs c.rows c.messages

/-- The error of the binding point: the commitment is valid and its two
points fail to separate its list. -/
noncomputable def bindErr {N W : Nat} (c : Commit K N W) (s : List K) : Bool := by
  classical
  exact decide c.valid && bindBad N W c.bind c.list s

/-- The binding point in the form `OracleRounds.oracleCost` takes: its
errors are at most `1 / 2^196` of the answers. -/
theorem bindPoint {N W : Nat} (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (c : Commit K N W) :
    2^196 * ((tuples dom 2).filter (bindErr c)).length ≤ 1 * (tuples dom 2).length := by
  classical
  by_cases v : c.valid
  · have vv := v
    obtain ⟨size,pos,fits,nc,depth,nb,depthb,uniq,nr,dr⟩ := v
    have cap : c.list.length ≤ L :=
      initCap N W c.code dom c.rs c.rows c.messages size pos nc depth nd sz uniq nr dr
    have poly := separates N W c.bind size pos fits nb depthb dom nd sz
    have e : bindErr c = bindBad N W c.bind c.list := by
      funext s
      simp [bindErr,vv]
    rw [e]
    exact bindMass2 N W c.bind dom nd sz poly c.list cap
  · have e : bindErr c = fun _ => false := by
      funext s
      simp [bindErr,v]
    rw [e]
    have z : (tuples dom 2).filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    rw [z]
    exact Nat.zero_le _

/-- An adversary that asks for binding points at most `T` times, of any
commitments and in any order, meets an exception on at most `T / 2^196` of
the tapes. `com` reads the commitment off an oracle point. -/
theorem bindOracle {N W : Nat} {P : Type} [DecidableEq P] (com : P → Commit K N W)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (s : Strat P (List K)) (T : Nat) (w : Within s T) (m : Nat) :
    2^196 * ((seqs (tuples dom 2) m).filter
      (fun t => hasBad (fun p a => bindErr (com p) a) (run s [] t))).length ≤
      T * 1 * (seqs (tuples dom 2) m).length :=
  oracleMax (tuples dom 2) (fun p a => bindErr (com p) a) (2^196) 1
    (fun p => bindPoint dom nd sz (com p)) s T w m

/-- A binding point with no error leaves a false claim doomed: if the
commitment is valid and the claim is false at its points, and the opening
is not doomed before its first batch, the points are an error. -/
theorem bindSound {N W : Nat} (c : Commit K N W) (v : c.valid) (full : ∀ u, u ∈ c.messages)
    (W0 : Fin N → K) (target : K) (s vals : List K) (len : s.length = vals.length)
    (wrong : FalseClaim N W c.bind c.list W0 target s vals)
    (alive : ¬ InitDoomed N W c.code c.rs c.rows (bindEqs N W c.bind W0 target s vals)) :
    bindErr c s = true := by
  classical
  cases e : bindBad N W c.bind c.list s
  · exact absurd (initOfFalse N W W c.code c.bind c.rs c.rows c.messages full W0 target s vals
      len e wrong) alive
  · simp [bindErr,v,e]

#print axioms bindPoint
#print axioms bindOracle
#print axioms bindSound
end Oracle

section Numbers
open AgreementLoss
/-- The list and the two points: `L^2 (2^17)^2` is below `2^60`, so the
exception is below `2^-196`; and the sixteen-lane message fits `2^17`. -/
theorem numbers :
    L * L * (2^17)^2 ≤ 2^60 ∧ 2^196 * 2^60 = q^2 ∧ 16*6384 ≤ 131072 ∧
      (128 + 2*13 + (128-17) - 1) / (128-17) = 2 := by decide
#print axioms numbers
end Numbers

end Fold15Init
