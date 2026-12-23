/-
  Connect the two-oracle commitment experiment to the adaptive field view.
  Check after W375Composition, W375Paths and W375Validation.
  The simulator gets a public client and
  a row decoder, both functions of the observed transcript and public tape.
  Only rows actually requested by the client must decode correctly. This
  is a conditional theorem about a protocol model, not a verified decoder
  for Rust's concrete proof bytes.
-/
import W375Composition
import W375Paths
import W375Validation
namespace Layer.Salted
open Lean.Grind Joint Coverage Transport Opening

variable {I S R H T : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]

def opened (rows : I → R) (salt : I → S) (label : I → H) (o : Oracle S R H) :
    Client I S R H T → List I
| .done _ => []
| .ask s r k => opened rows salt label o (k (o s r))
| .reveal i k => i :: opened rows salt label (put o (salt i) (rows i) (label i))
    (k (salt i) (rows i))

omit [DecidableEq I] in
theorem sameRun (rows decoded : I → R) (salt : I → S) (label : I → H)
    (o : Oracle S R H) (client : Client I S R H T)
    (matchRows : ∀ i ∈ opened rows salt label o client, rows i = decoded i) :
    simulate rows salt label o client = simulate decoded salt label o client := by
  induction client generalizing o with
  | done => rfl
  | ask s r k ih => rw [simulate,simulate]; exact ih _ _ matchRows
  | reveal i k ih =>
    rw [opened] at matchRows
    have e := matchRows i (by simp)
    rw [simulate,simulate,← e]
    exact ih _ _ _ (fun j h => matchRows j (List.mem_cons_of_mem _ h))

abbrev Tape (I S R H : Type) := Keys I S × Coins I S R H

def publicTapes (s : Seeds I S) (l : Universe I S R H) :=
  pairs s.worlds (fun _ => l.worlds)

omit [DecidableEq I] [DecidableEq S] [DecidableEq R] in
theorem transpose {A B : Type} (as : List A) (bs : List B)
    (da : as.Nodup) (db : bs.Nodup) :
    ((pairs as (fun _ => bs)).map Prod.swap).Perm (pairs bs (fun _ => as)) := by
  have nd : ((pairs as (fun _ => bs)).map Prod.swap).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (distinctPairs as bs da db)
    intro a b ne eq
    exact ne (congrArg Prod.swap eq)
  apply (List.perm_ext_iff_of_nodup nd (distinctPairs bs as db da)).2
  rintro ⟨b,a⟩
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,e⟩ := List.mem_map.mp h
    cases e
    exact memPairs.mpr (memPairs.mp hx).symm
  · intro h
    exact List.mem_map.mpr ⟨(a,b),memPairs.mpr (memPairs.mp h).symm,rfl⟩

variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

structure PublicReplay (I S R H F T : Type) where
  setup : Tape I S R H → Public Data F
  decode : Tape I S R H → View Data F → I → R
  client : Tape I S R H → View Data F → Client I S R H T

def PublicReplay.env (a : PublicReplay I S R H F T) :
    Surrounding (Tape I S R H) Data F T where
  setup := a.setup
  finish := fun e v => simulate (a.decode e v) e.2.salt e.2.label e.2.table (a.client e v)
  claim := fun _ _ => ⟨[],0⟩
  good := fun _ _ => true

-- The real client at fixed ideal labels and stream oracle. The labels can
-- determine roots and authentication paths, independently of unopened rows.
def clientAt (d : Session I S R H T) (e : Tape I S R H) :=
  (d.leaves e.1).see e.2.label

def recorded (a : PublicReplay I S R H F T) (w : Tape I S R H → Secret Data F)
    (e : Tape I S R H) (c : Joint.Coins F) :=
  observe (a.setup e) (real (a.setup e) (w e) c)

def Matches (a : PublicReplay I S R H F T) (w : Tape I S R H → Secret Data F)
    (make : Joint.Coins F → Session I S R H T) (e : Tape I S R H) (c : Joint.Coins F) :=
  let d := make c
  let v := recorded a w e c
  let rows := d.plan.rows e.2.label
  clientAt d e = a.client e v ∧
    ∀ i ∈ opened rows e.2.salt e.2.label e.2.table (clientAt d e), rows i = a.decode e v i

omit [DecidableEq I] [IsCharP F 2] in
theorem transcript (s : Seeds I S) (l : Universe I S R H) (u : Uniform F)
    (a : PublicReplay I S R H F T) (w : Tape I S R H → Secret Data F)
    (make : Joint.Coins F → Session I S R H T)
    (ok : ∀ e, ∀ c ∈ u.coins, Matches a w make e c) (test : T → Bool) :
    hits ((u.coins.map make).flatMap (idealGame s l)) test =
      hybrid u (publicTapes s l) a.env w test := by
  let es := publicTapes s l
  let f := fun p : Tape I S R H × Joint.Coins F =>
    a.env.finish p.1 (recorded a w p.1 p.2)
  let g := fun p : Joint.Coins F × Tape I S R H =>
    idealBoth (make p.1).plan ((make p.1).leaves p.2.1).see p.2.2
  have eq : (pairs u.coins (fun _ => es)).map g =
      (pairs u.coins (fun _ => es)).map (f ∘ Prod.swap) := by
    apply List.map_congr_left
    rintro ⟨c,e⟩ h
    obtain ⟨hc,hr⟩ := ok e c (memPairs.mp h).1
    change simulate ((make c).plan.rows e.2.label) e.2.salt e.2.label e.2.table
      (clientAt (make c) e) = _
    rw [sameRun _ _ _ _ _ _ hr,hc]
    rfl
  have perm := (transpose u.coins es u.nd (distinctPairs _ _ s.nd l.nd)).map f
  rw [List.map_map,← eq] at perm
  have pp : ((u.coins.map make).flatMap (idealGame s l)).Perm
      (es.flatMap fun e => u.coins.map fun c => f (e,c)) := by
    simp only [es,publicTapes,pairs,List.map_flatMap,List.map_map,Function.comp_def] at perm
    simp only [idealGame,game,List.flatMap_map]
    exact perm
  rw [hits,(pp.filter test).length_eq]
  change _ = hybrid u es a.env w test
  suffices h : ∀ xs : List (Tape I S R H),
      hits (xs.flatMap fun e => u.coins.map fun c => f (e,c)) test =
        hybrid u xs a.env w test from h es
  intro xs
  induction xs with
  | nil => simp [hits,hybrid,across]
  | cons e xs ih =>
    simp only [hits,hybrid,across,List.flatMap_cons,List.filter_append,List.length_append,
      List.filter_map,List.length_map,List.map_cons,List.sum_cons] at *
    rw [ih]; rfl

omit [DecidableEq I] [DecidableEq S] [DecidableEq R] [Field F] [IsCharP F 2] [DecidableEq F] in
theorem realSize (s : Seeds I S) (l : Universe I S R H) (u : Uniform F)
    (make : Joint.Coins F → Session I S R H T) :
    ((u.coins.map make).flatMap (realGame s l)).length =
      (publicTapes s l).length * u.coins.length := by
  rw [publicTapes,countPairs,Nat.mul_comm s.worlds.length]
  suffices h : ∀ cs : List (Joint.Coins F),
      ((cs.map make).flatMap (realGame s l)).length =
        l.worlds.length * s.worlds.length * cs.length from h _
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,realGame,gameSize,
      List.length_map,List.length_map,List.length_cons,Nat.mul_succ,Nat.add_comm]

-- Both oracle experiments are instantiated. No authentication or other
-- distribution distance is supplied by the caller. Matches is a pointwise
-- replay obligation on the specific protocol and decoder. The public
-- eligibility failure count must still be bounded for its actual queries.
theorem replayBound (s : Seeds I S) (l : Universe I S R H) (u : Uniform F)
    (a : PublicReplay I S R H F T) (w : Tape I S R H → Secret Data F)
    (make : Joint.Coins F → Session I S R H T)
    (ok : ∀ e, ∀ c ∈ u.coins, Matches a w make e c)
    (qs qh : Nat) (sizes : Limits s l)
    (budget : ∀ c ∈ u.coins, Within s l qs qh (make c))
    (b : Basis F) (law : ∀ x, b.tr x = partialTrace x 128)
    (path : Tape I S R H → View Data F → Path Data F)
    (inputs : ∀ e v, Reachable u (a.setup e) v →
      (checkedEnv b a.env path).good e v = true →
      ∃ h A B, Inputs b (a.setup e) (w e) v (path e v) h A B)
    (positive : 0 < (publicTapes s l).length * u.coins.length) (test : T → Bool) :
    let es := publicTapes s l
    let real := (u.coins.map make).flatMap (realGame s l)
    let sim := simulator u es a.env
    0 < sim.length ∧ real.length = sim.length ∧
      Near (2^256 * hits real test) (2^256 * hits sim test)
        (sim.length * (cost 2 qs + cost l.ids.length qh) +
          2^256 * badPaths u es (checkedEnv b a.env path)) := by
  have bd : ∀ d ∈ u.coins.map make, Within s l qs qh d := by
    intro d hd
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp hd
    exact budget c h
  have eq := transcript s l u a w make ok test
  have auth := commitments s l _ qs qh sizes bd test
  rw [eq,realSize] at auth
  have fields := checkedFields b law u (publicTapes s l) a.env path w inputs test
  have left := Nat.mul_le_mul_left (2^256) fields.1
  have right := Nat.mul_le_mul_left (2^256) fields.2
  dsimp only
  rw [simSize,realSize]
  refine ⟨positive,rfl,?_⟩
  rw [Nat.mul_add] at left right
  unfold Near at *
  omega

-- For the wide profile, split off the final projection under fresh folds.
-- The remaining count still includes every joint failure on full projections.
theorem wideReplay (s : Seeds I S) (l : Universe I S R H) (u : Uniform F)
    (a : PublicReplay I S R H F T) (w : Tape I S R H → Secret Data F)
    (make : Joint.Coins F → Session I S R H T)
    (ok : ∀ e, ∀ c ∈ u.coins, Matches a w make e c)
    (qs qh : Nat) (sizes : Limits s l)
    (budget : ∀ c ∈ u.coins, Within s l qs qh (make c))
    (b : Basis F) (law : ∀ x, b.tr x = partialTrace x 128)
    (path : Tape I S R H → View Data F → Path Data F)
    (inputs : ∀ e v, Reachable u (a.setup e) v →
      (checkedEnv b a.env path).good e v = true →
      ∃ h A B, Inputs b (a.setup e) (w e) v (path e v) h A B)
    (positive : 0 < (publicTapes s l).length * u.coins.length)
    (leaves : l.ids.length = wideLeaves)
    (draws : Tape I S R H → View Data F → List F)
    (alpha : Alphabet F) (size : alpha.elems.length = 2^128)
    (ms : List (Mixer Data F)) (legal : ∀ m ∈ ms, Legal m)
    (dist : ((views u (publicTapes s l) a.env).map (sampleOf a.env draws)).Perm
      (ms.flatMap (fresh alpha))) (test : T → Bool) :
    let es := publicTapes s l
    let real := (u.coins.map make).flatMap (realGame s l)
    let sim := simulator u es a.env
    0 < sim.length ∧ real.length = sim.length ∧
      Near (2^256 * hits real test) (2^256 * hits sim test)
        (sim.length * (2 * (1 + qs) + 589824 * (589823 + qh)) +
          2^256 * (sim.length / 2^117 + remaining u es (checkedEnv b a.env path) draws)) := by
  obtain ⟨pos,eq,h⟩ := replayBound s l u a w make ok qs qh sizes budget b law path inputs
    positive test
  refine ⟨pos,eq,?_⟩
  rw [leaves,wideCost] at h
  have loss := freshLoss u (publicTapes s l) (checkedEnv b a.env path) draws alpha size ms legal dist
  rw [← simSize u (publicTapes s l) a.env] at loss
  have bound := Nat.mul_le_mul_left (2^256) loss
  unfold Near at *
  omega

-- BEEP final_rows sends every lane except the first with nonzero weight.
-- As in the Rust verifier, expected is the evaluation of the public final
-- message at the queried position. The caller supplies the fold relation.
open W375Projection in
def laneDot (weights row : List F) : F :=
  sum (fun p => p.1 * p.2) (weights.zip row)

def transmit : List F → List F → List F
| w::ws, y::ys => if w = 0 then y :: transmit ws ys else ys
| _, _ => []

def restore : List F → List F → F → Option (List F)
| [], _, _ => none
| w::ws, values, expected =>
  if w = 0 then
    match values with
    | [] => none
    | y::ys => (restore ws ys expected).map (y :: ·)
  else some (((expected + laneDot ws values) * w⁻¹) :: values)

open W375Projection in
theorem decodeRow (weights row : List F)
    (norm : sum (fun x => x) weights = 1) (len : row.length = weights.length) :
    (transmit weights row).length + 1 = row.length ∧
    restore weights (transmit weights row) (laneDot weights row) = some row := by
  induction weights generalizing row with
  | nil => simp only [sum] at norm; grind
  | cons w ws ih =>
    cases row with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have eq : laneDot (w::ws) (y::ys) = w*y + laneDot ws ys := by
        simp only [laneDot,List.zip_cons_cons,sum]
      by_cases h : w = 0
      · subst w
        have n : sum (fun x => x) ws = 1 := by rw [sum] at norm; grind
        obtain ⟨l,e⟩ := ih ys n len
        have same : laneDot (0::ws) (y::ys) = laneDot ws ys := by rw [eq]; grind
        simp only [same,transmit,restore,ite_true,e,List.length_cons,Option.map_some]
        exact ⟨by omega,True.intro⟩
      · have inv := Field.inv_mul_cancel h
        simp only [transmit,restore,ite_eq_right h,List.length_cons,eq]
        grind

open W375Projection in
theorem finalRow (point row : List F) (len : row.length = (eqWeights point).length)
    (expected : F) (fold : laneDot (eqWeights point) row = expected) :
    restore (eqWeights point) (transmit (eqWeights point) row) expected = some row := by
  rw [← fold]
  exact (decodeRow _ _ (eqNormalized point) len).2

#print axioms sameRun
#print axioms finalRow
#print axioms transcript
#print axioms replayBound
#print axioms wideReplay
end Layer.Salted
