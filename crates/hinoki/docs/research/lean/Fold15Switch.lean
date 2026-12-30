/-
Fold15Switch • Lean 4.24.0 • Std only • imports Fold15, Fold15Rounds, Fold15Erasures
Run  LEAN_PATH=<dir of the compiled modules> lean -DwarningAsError=true Fold15Switch.lean

The switch from the first BEEP level to the second, with the first
level's agreement raised to a + 256 by its four folds (issue 1433).

Protocol (crates/hinoki/src/pcs/beep/mod.rs, `prove_or_verify`, the
branch `level + 1 < levels`). After the last fold's batch weights the
prover commits the folded one-lane message under a new root. The
verifier draws `binding_samples` points (the pins, no work before
them), the prover answers the message's values there, the verifier
does `query_work` bits of work and draws 35 distinct first-tree rows,
the prover opens them, the verifier folds each opened row with the four
challenges, does `batch_work` bits of work and draws 1 + 2 + 35
weights. The second level's claim is the weighted sum of: the last
fold's batched equation, one equation a pin, one equation a queried row
("the message's value at the row's point is the folded opened row").

States, after the new root:
  after the pins      `pinBad cs s = false`: no two members of the second
                      level's list `cs` have the same values at the pins
  after the rows      `¬ Lucky2`: no member of `cs` passes every
                      equation of the switch on its own
  after the weights   `¬ Pass2`: no member of `cs` passes the batched
                      equation, so the second level starts doomed

Proved
* `distinctQueries`. If fewer than a + 256 rows satisfy a predicate, at
  most 2^-111 of the ordered draws of 35 distinct rows stay inside
  them. Counted exactly as falling factorials (`arrSize`, `arrAll`) and
  closed with the base file's certificate `wide`, which is the bound at
  a + 256 that `distinct_queries(positions, final_agreement, bits)`
  computes. The state after the last fold gives agreement at most
  a + 255, so the Rust is conservative by one row, in the safe
  direction.
* `pinMass`, `pinMass2`, `pinUnique`. Two different one-lane messages
  have values that differ as a nonzero polynomial of degree below 2^16
  in the point (`separates`, from `Fold15.scalarPoly`), so at most
  `|cs|^2 (2^16)^b` blocks of `b` pins leave two members of `cs`
  alike: 2^-206 of the blocks for two pins and a list of at most 2^9.
  Outside them the values at the pins name at most one member.
* `queryStep`. Outside the pin exception, whatever values the prover
  sends at the pins, the lucky draws of rows are inside the agreement
  of ONE member of the list: any two members that pass the pin
  equations are equal. So the query term is 2^-111 for the whole list.
  The list's size is not paid on this term; it is paid at the pins
  (2^18 of the 2^224 there) and at the weights.
* `batchBudgetM`, `batchStep`. The base file's seven-equation batch for
  any number of equations: weights for which a member that fails some
  equation passes the combination are at most `|cs| q^(m-1)` of `q^m`.
* `switchRounds`, `switchSum`. Tapes (pins, (work, rows), (work,
  weights)); the prover's values at the pins are any function of the
  pins. From the first level's state after its last fold, the tapes on
  which both work checks pass and the second level does not start
  doomed are at most 2^-206 + 2^-129 + 1/q of all tapes, the three terms
  in the order of the messages, with 18 bits of work before the rows
  and 9 before the weights.
* `switchAfterLastFold`. The same from `Fold15Rounds.Doomed3` of fold 3
  for the total word, with the last fold's batched equation as the
  first equation of the switch (`farOfDoomed3`, `totalLink`,
  `encodedOne`). `erasedLink` is the link for the partial word of
  `Fold15Erasures` under `Extracts`.

Assumed, as hypotheses of the theorems
* The second level's list: `cs` is any list of at most 2^9 messages
  fixed before the pins. That the messages within the second level's
  agreement of the word under the new root number at most 455 (fixture:
  131,072 rows, lane degree 399, agreement 7,360) or 454 (the 5×5 key on
  main: 394, 7,315) is the second level's Johnson bound and is not
  proved here. Nor is anything about the second level's own folds and
  queries, which the raise does not touch.
* The opened rows: `fv r` is the committed row at `r` folded at the
  four challenges, and a query set is accepted only if every row
  `opens`. For the total word that is every row. For a partial word it
  is `Fold15Erasures.Extracts`.
* Fresh tapes: a work word and what is drawn after it are independent
  uniform coordinates, the pins are uniform with no work, and the rows
  are a uniform draw of 35 distinct rows (see `arr`).
* The shape of the equations: `scalar N code 1 z` is the row
  `basis.at(log, z)`, for pins and for row points alike.

Sizes. `a`, `n` and the certificate `wide` are the base file's, so the
file holds at whichever size the imported `Fold15` has: the fixture
(a = 57886, a + 256 = 58142, lane degree 6384) or the 5×5 key on main
(a = 57523, a + 256 = 57779, lane degree 6304). The second level's
numbers enter only through `cs.length ≤ 2^9`, two pins, and the two
gates (`numbers`).
-/
import Fold15Rounds
import Fold15Erasures
namespace Fold15Switch
open Fold15 Adaptive AgreementLoss

section Arrangements
variable {A B : Type} [DecidableEq A]

/-- The ordered draws of `k` distinct elements of `xs`, the last drawn
first. `Transcript::positions` draws uniform positions and keeps the
distinct ones until it has `k`, so it gives a uniform `k`-subset. Each
subset is `k!` of these draws and the events below do not read the
order, so a fraction of the draws is the same fraction of the subsets. -/
def arr (xs : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => (arr xs k).flatMap fun t =>
      (xs.filter (fun x => decide (x ∉ t))).map (fun x => x :: t)

theorem arrMem (xs : List A) (k : Nat) (t : List A) (ht : t ∈ arr xs k) :
    t.length = k ∧ t.Nodup ∧ ∀ x ∈ t, x ∈ xs := by
  induction k generalizing t with
  | zero =>
    simp [arr] at ht
    subst ht
    simp
  | succ k ih =>
    rw [arr,List.mem_flatMap] at ht
    obtain ⟨s,hs,h⟩ := ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨len,nd,sub⟩ := ih s hs
    have m := List.mem_filter.mp hx
    have nx : x ∉ s := of_decide_eq_true m.2
    refine ⟨by simp [len],List.nodup_cons.mpr ⟨nx,nd⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact m.1
    · exact sub y h

theorem removeOne (l : List A) (nd : l.Nodup) (y : A) (hy : y ∈ l) :
    (l.filter (fun x => decide (x ≠ y))).length + 1 = l.length := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    obtain ⟨nz,nl⟩ := List.nodup_cons.mp nd
    by_cases e : z = y
    · subst e
      have keep : l.filter (fun x => decide (x ≠ z)) = l :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun h => nz (h ▸ hx)))
      rw [List.filter_cons,if_neg (by simp),keep,List.length_cons]
    · have yl : y ∈ l := (List.mem_cons.mp hy).resolve_left (fun h => e h.symm)
      have t := ih nl yl
      simp only [List.filter_cons,show decide (z ≠ y) = true from decide_eq_true e,if_true,
        List.length_cons]
      omega

/-- The elements of a duplicate-free list outside a duplicate-free part
of it. -/
theorem missLen (zs : List A) (nd : zs.Nodup) (t : List A) (tn : t.Nodup)
    (sub : ∀ x ∈ t, x ∈ zs) :
    (zs.filter (fun x => decide (x ∉ t))).length + t.length = zs.length := by
  induction t with
  | nil => simp
  | cons y t ih =>
    obtain ⟨ny,nt⟩ := List.nodup_cons.mp tn
    have prev := ih nt (fun x hx => sub x (by simp [hx]))
    have split : zs.filter (fun x => decide (x ∉ y::t)) =
        (zs.filter (fun x => decide (x ∉ t))).filter (fun x => decide (x ≠ y)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h1 : x = y <;> by_cases h2 : x ∈ t <;> simp [h1,h2]
    have mem : y ∈ zs.filter (fun x => decide (x ∉ t)) :=
      List.mem_filter.mpr ⟨sub y (by simp),decide_eq_true ny⟩
    have one := removeOne _ (nd.filter _) y mem
    rw [split,List.length_cons]
    omega

omit [DecidableEq A] in
theorem sumConst (l : List B) (f : B → Nat) (c : Nat) (h : ∀ x ∈ l, f x = c) :
    sumN l f = l.length * c := by
  have u := capN l f c (fun x hx => Nat.le_of_eq (h x hx))
  have v := floorN l f c (fun x hx => Nat.le_of_eq (h x hx).symm)
  omega

omit [DecidableEq A] in
theorem sumMap (l : List B) (h : B → A) (g : A → Nat) :
    sumN (l.map h) g = sumN l (fun x => g (h x)) := by
  simp [sumN,List.map_map,Function.comp_def]

/-- There are `n (n-1) ... (n-k+1)` ordered draws of `k` distinct rows. -/
theorem arrSize (xs : List A) (nd : xs.Nodup) (k : Nat) :
    (arr xs k).length = fall xs.length k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [arr,List.length_flatMap]
    change sumN (arr xs k) _ = fall xs.length k * (xs.length - k)
    rw [sumConst _ _ (xs.length - k),ih]
    intro t ht
    obtain ⟨len,tn,sub⟩ := arrMem xs k t ht
    have m := missLen xs nd t tn sub
    rw [List.length_map]
    omega

/-- The draws that stay inside a set of `m` rows number at most
`m (m-1) ... (m-k+1)`. -/
theorem arrAll (xs : List A) (nd : xs.Nodup) (p : A → Bool) (k : Nat) :
    sumN (arr xs k) (fun t => bit (t.all p)) ≤ fall (xs.filter p).length k := by
  induction k with
  | zero => simp [arr,sumN,bit,fall]
  | succ k ih =>
    rw [arr,flatSum]
    have step : ∀ t ∈ arr xs k,
        sumN ((xs.filter (fun x => decide (x ∉ t))).map (fun x => x :: t))
          (fun s => bit (s.all p)) ≤
        ((xs.filter p).length - k) * bit (t.all p) := by
      intro t ht
      obtain ⟨len,tn,sub⟩ := arrMem xs k t ht
      rw [sumMap]
      cases hp : t.all p
      · have z := capN (xs.filter (fun x => decide (x ∉ t)))
          (fun x => bit ((x :: t).all p)) 0 (by
            intro x _
            simp [List.all_cons,hp,bit])
        rw [show bit false = 0 from rfl,Nat.mul_zero]
        exact Nat.le_trans z (Nat.le_of_eq (Nat.mul_zero _))
      · have e : (fun x => bit ((x :: t).all p)) = (fun x => bit (p x)) := by
          funext x
          simp [List.all_cons,hp]
        rw [e,countFilter]
        have comm : (xs.filter (fun x => decide (x ∉ t))).filter p =
            (xs.filter p).filter (fun x => decide (x ∉ t)) := by
          rw [List.filter_filter,List.filter_filter]
          apply List.filter_congr
          intro x _
          exact Bool.and_comm _ _
        have m := missLen (xs.filter p) (nd.filter p) t tn (by
          intro x hx
          exact List.mem_filter.mpr ⟨sub x hx,List.all_eq_true.mp hp x hx⟩)
        rw [comm]
        simp only [bit,if_true]
        omega
    refine Nat.le_trans (leN _ _ _ step) ?_
    rw [scaleN,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ih

omit [DecidableEq A] in
theorem fallMono (m m' : Nat) (h : m ≤ m') (k : Nat) : fall m k ≤ fall m' k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.mul_le_mul ih (Nat.sub_le_sub_right h k)

/-- The first-level query bound at the raised agreement. If fewer than
`a + 256` of the `n` rows satisfy `p`, at most `2^-111` of the ordered
draws of 35 distinct rows stay inside them. The premise is strict, as
the state after the last fold gives it, and the certificate `wide` is
taken at `a + 256` itself, as `distinct_queries` takes it: the Rust is
conservative by one row. -/
theorem distinctQueries (rows : List A) (nd : rows.Nodup) (nr : rows.length = n)
    (p : A → Bool) (far : sumN rows (fun r => bit (p r)) < a+4*64) :
    2^111 * ((arr rows 35).filter (fun t => t.all p)).length ≤ (arr rows 35).length := by
  rw [← countFilter,arrSize rows nd,nr]
  have c := arrAll rows nd p 35
  rw [countFilter] at far
  have m := fallMono _ _ (Nat.le_of_lt far) 35
  have w := wide
  unfold checks at w
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans c m)) w.2.2.2.2.1
#print axioms distinctQueries
end Arrangements

section Union
variable {S T : Type}
/-- A draw that is bad for some member is counted once for each. -/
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

theorem pairMem {X Y : Type} (xs : List X) (ys : List Y) (p : X × Y)
    (h : p ∈ pairs xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  unfold pairs at h
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact ⟨hx,hy⟩
end Union

section Pins
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N : Nat) (code : List K)

/-- The value of the one-lane message `u` at the point `z`: the row
`basis.at(log, z)` of the Rust, which is also the row of a first-tree
position and of a pin. -/
def ev (u : Fin N → K) (z : K) : K := dot u (scalar N code 1 z) (List.finRange N)

/-- Two different messages have the same value at every point of `s`. -/
noncomputable def pinClash (s : List K) (p : (Fin N → K) × (Fin N → K)) : Bool := by
  classical
  exact decide (p.1 ≠ p.2) && s.all (fun z => decide (ev N code p.1 z - ev N code p.2 z = 0))

/-- The pins `s` fail to tell two members of the list apart. -/
noncomputable def pinBad (cs : List (Fin N → K)) (s : List K) : Bool :=
  (pairs cs cs).any (pinClash N code s)

/-- The values of two different messages differ as a nonzero polynomial
of degree below 2^16 in the point. -/
def Separates : Prop :=
  ∀ u v : Fin N → K, u ≠ v →
    Deg 65535 (fun z => ev N code u z - ev N code v z) ∧ ∃ z, ev N code u z - ev N code v z ≠ 0

/-- At the geometry of the last fold the base file's `scalarPoly` gives
the separation. -/
theorem separates (lanes dl : Nat) (geometry : geometry5 N 1 lanes dl)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) : Separates N code := by
  intro u v ne
  have g := geometryFacts geometry
  exact scalarPoly N 1 65535 code nc (by decide)
    (by
      intro i hi
      rw [depth,Nat.div_one]
      have := g.1
      omega)
    g.2.2.2.1 (by decide) dom nd sz u v ne

theorem perPair (b : Nat) (dom : List K) (nd : dom.Nodup) (poly : Separates N code)
    (p : (Fin N → K) × (Fin N → K)) :
    sumN (tuples dom b) (fun s => bit (pinClash N code s p)) ≤ (2^16)^b := by
  classical
  rw [countFilter]
  by_cases e : p.1 = p.2
  · have nil : (tuples dom b).filter (fun _ => false) = [] := by
      simp [List.eq_nil_iff_forall_not_mem]
    simp [pinClash,e,nil]
  obtain ⟨degree,nz⟩ := poly _ _ e
  let t := fun z => decide (ev N code p.1 z - ev N code p.2 z = 0)
  have h : (fun s => pinClash N code s p) = (fun s : List K => s.all t) := by
    funext s
    simp [pinClash,e,t]
  rw [h,tupleFilter,tupleSize]
  have r := rootCount _ _ degree nz _ (nd.filter t)
    (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)
  exact Nat.pow_le_pow_left (Nat.le_trans r (by decide)) _

/-- Second message of the switch. Few blocks of `b` pins leave two
members of a list of `cs.length` messages with the same values. -/
theorem pinMass (b : Nat) (dom : List K) (nd : dom.Nodup) (poly : Separates N code)
    (cs : List (Fin N → K)) :
    sumN (tuples dom b) (fun s => bit (pinBad N code cs s)) ≤
      cs.length * cs.length * (2^16)^b := by
  have u := anyUnion (tuples dom b) (pairs cs cs) (fun s p => pinClash N code s p)
  have c := capN (pairs cs cs)
    (fun p => sumN (tuples dom b) (fun s => bit (pinClash N code s p))) ((2^16)^b)
    (fun p _ => perPair N code b dom nd poly p)
  rw [pairSize] at c
  exact Nat.le_trans u c

/-- With the two pins of the Rust and a list of at most 2^9 messages
the exceptional blocks are at most 2^-206 of all blocks. -/
theorem pinMass2 (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (poly : Separates N code) (cs : List (Fin N → K)) (cap : cs.length ≤ 2^9) :
    2^206 * ((tuples dom 2).filter (pinBad N code cs)).length ≤ (tuples dom 2).length := by
  rw [← countFilter,tupleSize,sz]
  have m := pinMass N code 2 dom nd poly cs
  have c : cs.length * cs.length * (2^16)^2 ≤ 2^9 * 2^9 * (2^16)^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul cap cap)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans m c)) (by decide)

/-- Outside the exception, the values at the pins name one member. -/
theorem pinUnique (cs : List (Fin N → K)) (s : List K) (good : pinBad N code cs s = false)
    (u v : Fin N → K) (hu : u ∈ cs) (hv : v ∈ cs)
    (eq : ∀ z ∈ s, ev N code u z = ev N code v z) : u = v := by
  classical
  apply Classical.byContradiction
  intro ne
  have c : pinClash N code s (u,v) = true := by
    rw [pinClash,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨ne,?_⟩
    intro z hz
    rw [decide_eq_true_eq,eq z hz]
    grind
  have ok : pinBad N code cs s = true := List.any_eq_true.mpr ⟨(u,v),paired _ _ hu hv,c⟩
  simp [good] at ok
#print axioms separates
#print axioms pinMass2
#print axioms pinUnique
end Pins

section Batch
open Lean.Grind
variable {K I : Type} [Field K] [IsCharP K 2]

/-- `Fold15.batchAll` for any number of equations and any list. -/
theorem batchAllM (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (m : Nat)
    (ds : List (List K)) (bad : ∀ d ∈ ds, d.length = m ∧ ∃ x ∈ d, x ≠ 0) :
    sumN (tuples dom m) (fun g => bit (ds.any (fun d => cancels d g))) ≤
      ds.length * q^(m-1) := by
  have u := anyUnion (tuples dom m) ds (fun g d => cancels d g)
  refine Nat.le_trans u (capN ds _ _ ?_)
  intro d hd
  obtain ⟨len,nz⟩ := bad d hd
  have b := batchCount dom nd sz d nz
  rw [len] at b
  exact b

/-- `Fold15.batchBudget` for any number of equations: the weights that
cancel the residuals of a faulty member of `cs`. -/
theorem batchBudgetM (is : List I) (es : List (Equation I K)) (cs : List (I → K))
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) :
    sumN (tuples dom es.length) (fun gs => bit (batchBad is es cs gs)) ≤
      cs.length * q^(es.length-1) := by
  classical
  unfold batchBad
  refine Nat.le_trans (batchAllM dom nd sz es.length _ ?_) ?_
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have h := (List.mem_filter.mp hu).2
    unfold faulty at h
    obtain ⟨e,he,nz⟩ := _root_.of_decide_eq_true h
    exact ⟨by rw [List.length_map],_,List.mem_map.mpr ⟨e,he,rfl⟩,nz⟩
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
#print axioms batchBudgetM
end Batch

section Switch
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (N : Nat) (code : List K) (cs : List (Fin N → K)) (W0 : Fin N → K) (c0 : K)
  (b : Nat) (fv : K → K) (opens : K → Bool)

/-- One equation for each pin: the message's value at the pin is the
value the prover sent for it. -/
def pinEqs (s : List K) (cl : Fin b → K) : List (Equation (Fin N) K) :=
  (List.finRange b).map (fun i => (scalar N code 1 (s.getD i.val 0),cl i))

/-- One equation for each queried row: the message's value at the row's
point is the opened row folded at the level's challenges. -/
def queryEqs (t : List K) : List (Equation (Fin N) K) :=
  t.map (fun r => (scalar N code 1 r,fv r))

/-- The equations the switch batches, in the order of the weights: the
last fold's batched equation, the pins, the queried rows. -/
def switchEqs (s : List K) (cl : Fin b → K) (t : List K) : List (Equation (Fin N) K) :=
  (W0,c0) :: (pinEqs N code b s cl ++ queryEqs N code fv t)

omit [IsCharP K 2] [DecidableEq K] in
theorem switchLen (s : List K) (cl : Fin b → K) (t : List K) :
    (switchEqs N code W0 c0 b fv s cl t).length = 1+b+t.length := by
  simp [switchEqs,pinEqs,queryEqs]
  omega

/-- Every queried row was opened, and some member of the second level's
list passes each equation of the switch on its own. -/
def Lucky2 (s : List K) (cl : Fin b → K) (t : List K) : Prop :=
  (∀ r ∈ t, opens r = true) ∧ ∃ u ∈ cs,
    ∀ e ∈ switchEqs N code W0 c0 b fv s cl t, dot u e.1 (List.finRange N) = e.2

noncomputable def luckyB (s : List K) (cl : Fin b → K) (t : List K) : Bool := by
  classical
  exact decide (Lucky2 N code cs W0 c0 b fv opens s cl t)

omit [IsCharP K 2] [DecidableEq K] in
theorem luckyIff (s : List K) (cl : Fin b → K) (t : List K) :
    luckyB N code cs W0 c0 b fv opens s cl t = true ↔
      Lucky2 N code cs W0 c0 b fv opens s cl t := by
  classical
  unfold luckyB
  exact decide_eq_true_iff

/-- Every queried row was opened, and some member of the second level's
list passes the one equation batched with the weights `gs`: the second
level does not start doomed. -/
def Pass2 (s : List K) (cl : Fin b → K) (t gs : List K) : Prop :=
  (∀ r ∈ t, opens r = true) ∧ ∃ u ∈ cs,
    dot u (combine (switchEqs N code W0 c0 b fv s cl t) gs).1 (List.finRange N) =
      (combine (switchEqs N code W0 c0 b fv s cl t) gs).2

noncomputable def passB (s : List K) (cl : Fin b → K) (t gs : List K) : Bool := by
  classical
  exact decide (Pass2 N code cs W0 c0 b fv opens s cl t gs)

omit [IsCharP K 2] [DecidableEq K] in
theorem passIff (s : List K) (cl : Fin b → K) (t gs : List K) :
    passB N code cs W0 c0 b fv opens s cl t gs = true ↔
      Pass2 N code cs W0 c0 b fv opens s cl t gs := by
  classical
  unfold passB
  exact decide_eq_true_iff

/-- Third message of the switch: the queried rows. `far` is the first
level's state after its last fold: a message that passes the last
batched equation agrees with the folded first-tree word on fewer than
`a + 256` rows. `link` says an opened row on which a message has the
opened value is a row of that agreement.

Outside the pin exception one member `u0` of the list has the values the
prover sent at the pins, whatever the queried rows are. A draw of rows
is lucky only if all of them are in the agreement of `u0`, so the bound
is that of one message: the list is not summed over. -/
theorem queryStep (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (ag : (Fin N → K) → K → Bool)
    (far : ∀ u, dot u W0 (List.finRange N) = c0 → sumN rs (fun r => bit (ag u r)) < a+4*64)
    (link : ∀ u r, opens r = true → ev N code u r = fv r → ag u r = true)
    (s : List K) (len : s.length = b) (good : pinBad N code cs s = false) (cl : Fin b → K) :
    2^111 * ((arr rs 35).filter (luckyB N code cs W0 c0 b fv opens s cl)).length ≤
      (arr rs 35).length := by
  classical
  by_cases none : ∀ t ∈ arr rs 35, luckyB N code cs W0 c0 b fv opens s cl t = false
  · have e : (arr rs 35).filter (luckyB N code cs W0 c0 b fv opens s cl) = [] :=
      List.filter_eq_nil_iff.mpr (fun t ht => by simp [none t ht])
    rw [e]
    simp
  · have some : ∃ t0 ∈ arr rs 35, luckyB N code cs W0 c0 b fv opens s cl t0 = true := by
      apply Classical.byContradiction
      intro h
      apply none
      intro t ht
      cases e : luckyB N code cs W0 c0 b fv opens s cl t with
      | false => rfl
      | true => exact absurd ⟨t,ht,e⟩ h
    obtain ⟨t0,_,l0⟩ := some
    obtain ⟨_,u0,hu0,ok0⟩ := (luckyIff N code cs W0 c0 b fv opens s cl t0).mp l0
    have first : dot u0 W0 (List.finRange N) = c0 := ok0 (W0,c0) (by simp [switchEqs])
    have le := Fold15Rounds.filterLe (arr rs 35) (luckyB N code cs W0 c0 b fv opens s cl)
      (fun t => t.all (ag u0)) (by
        intro t _ lt
        obtain ⟨op,u,hu,ok⟩ := (luckyIff N code cs W0 c0 b fv opens s cl t).mp lt
        have same : u = u0 := pinUnique N code cs s good u u0 hu hu0 (by
          intro z hz
          obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
          have idx : i.val < b := by have := i.isLt; omega
          have gi : s.getD (⟨i.val,idx⟩ : Fin b).val 0 = s.get i := by
            simp [List.getD]
          have mem (cl' : Fin b → K) (t' : List K) :
              (scalar N code 1 (s.getD (⟨i.val,idx⟩ : Fin b).val 0),cl' ⟨i.val,idx⟩) ∈
                switchEqs N code W0 c0 b fv s cl' t' := by
            apply List.mem_cons_of_mem
            apply List.mem_append_left
            refine List.mem_map.mpr ⟨⟨i.val,idx⟩,?_,rfl⟩
            apply List.mem_iff_get.mpr
            refine ⟨⟨i.val,by rw [List.length_finRange]; exact idx⟩,?_⟩
            apply Fin.ext
            simp
          have m1 := ok _ (mem cl t)
          have m2 := ok0 _ (mem cl t0)
          rw [gi] at m1 m2
          exact m1.trans m2.symm)
        subst same
        apply List.all_eq_true.mpr
        intro r hr
        apply link u r (op r hr)
        exact ok (scalar N code 1 r,fv r) (by
          apply List.mem_cons_of_mem
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨r,hr,rfl⟩))
    exact Nat.le_trans (Nat.mul_le_mul_left _ le)
      (distinctQueries rs dr nr (ag u0) (far u0 first))

omit [DecidableEq K] in
/-- Fourth message of the switch: the batch weights. If no member of
the list passes every equation on its own, the weights for which one
passes their combination cancel the residuals of a faulty member. They
number at most `cs.length q^(m-1)` of the `q^m` blocks of weights. -/
theorem batchStep (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (s : List K) (cl : Fin b → K) (t : List K) (m : Nat)
    (hm : (switchEqs N code W0 c0 b fv s cl t).length = m)
    (unlucky : luckyB N code cs W0 c0 b fv opens s cl t = false) :
    ((tuples dom m).filter (passB N code cs W0 c0 b fv opens s cl t)).length ≤
      cs.length * q^(m-1) := by
  classical
  have le := Fold15Rounds.filterLe (tuples dom m) (passB N code cs W0 c0 b fv opens s cl t)
    (batchBad (List.finRange N) (switchEqs N code W0 c0 b fv s cl t) cs) (by
      intro gs _ pg
      obtain ⟨op,u,hu,ok⟩ := (passIff N code cs W0 c0 b fv opens s cl t gs).mp pg
      cases g : batchBad (List.finRange N) (switchEqs N code W0 c0 b fv s cl t) cs gs with
      | true => rfl
      | false =>
        have all := unbatch (List.finRange N) _ cs gs g u hu ok
        have l : luckyB N code cs W0 c0 b fv opens s cl t = true :=
          (luckyIff N code cs W0 c0 b fv opens s cl t).mpr ⟨op,u,hu,all⟩
        rw [unlucky] at l
        cases l)
  have bud := batchBudgetM (List.finRange N) (switchEqs N code W0 c0 b fv s cl t) cs dom nd sz
  rw [hm,countFilter] at bud
  exact Nat.le_trans le bud
#print axioms queryStep
#print axioms batchStep
end Switch

section Rounds
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] [DecidableEq K]
variable (N : Nat) (code : List K) (cs : List (Fin N → K)) (W0 : Fin N → K) (c0 : K)
  (fv : K → K) (opens : K → Bool)

/-- The switch as three verifier messages after the new root: two pins,
the work-gated draw of 35 distinct first-tree rows, the work-gated
weights. The prover's values at the pins `cl` are any function of the
pins. A tape is (pins, (work, rows), (work, weights)).

From the first level's state after its last fold (`far`), the tapes on
which both work checks pass and the second level does not start doomed
are at most `e1 + e2 + e3`: a pin exception (at most 2^-206 of the
tapes), a draw of rows inside the agreement of the one member the pins
name (2^-111, and 2^-129 with 18 bits of work), and weights that cancel
the residuals of a faulty member of the list (`cs.length / q`, and
`1 / q` with 9 bits of work for a list of at most 2^9). -/
theorem switchRounds {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^46) (gate2 : (work.filter pass2).length ≤ 2^55)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (poly : Separates N code) (cap : cs.length ≤ 2^9)
    (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (ag : (Fin N → K) → K → Bool)
    (far : ∀ u, dot u W0 (List.finRange N) = c0 → sumN rs (fun r => bit (ag u r)) < a+4*64)
    (link : ∀ u r, opens r = true → ev N code u r = fv r → ag u r = true)
    (cl : List K → Fin 2 → K) :
    let tapes := pairs (tuples dom 2)
      (pairs (pairs work (arr rs 35)) (pairs work (tuples dom (1+2+35))))
    let event := fun t : List K × (U × List K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        passB N code cs W0 c0 2 fv opens t.1 (cl t.1) t.2.1.2 t.2.2.2
    ∃ e1 e2 e3 : Nat, (tapes.filter event).length ≤ e1 + e2 + e3 ∧
      2^206 * e1 ≤ tapes.length ∧ 2^129 * e2 ≤ tapes.length ∧ q * e3 ≤ tapes.length := by
  intro tapes event
  let lucky := fun (s t : List K) => luckyB N code cs W0 c0 2 fv opens s (cl s) t
  let pass := fun (s t gs : List K) => passB N code cs W0 c0 2 fv opens s (cl s) t gs
  apply Fold15Rounds.threeRounds (tuples dom 2) (pairs work (arr rs 35))
    (pairs work (tuples dom (1+2+35))) (2^206) (2^129) q
    (pinBad N code cs)
    (fun s p => !pinBad N code cs s && (pass1 p.1 && lucky s p.2))
    (fun s p1 p2 => pass2 p2.1 && (!lucky s p1.2 && pass s p1.2 p2.2))
    event
  · intro s p1 p2 h
    have h' : (pass1 p1.1 && pass2 p2.1 && pass s p1.2 p2.2) = true := h
    show pinBad N code cs s = true ∨
      (!pinBad N code cs s && (pass1 p1.1 && lucky s p1.2)) = true ∨
      (pass2 p2.1 && (!lucky s p1.2 && pass s p1.2 p2.2)) = true
    revert h'
    cases pinBad N code cs s <;> cases lucky s p1.2 <;>
      cases pass1 p1.1 <;> cases pass2 p2.1 <;> cases pass s p1.2 p2.2 <;> decide
  · exact pinMass2 N code dom nd sz poly cs cap
  · intro s hs
    have len := tupleLen dom 2 s hs
    cases pb : pinBad N code cs s
    · have qs := queryStep N code cs W0 c0 2 fv opens rs dr nr ag far link s len pb (cl s)
      have e : (fun p : U × List K => !false && (pass1 p.1 && lucky s p.2)) =
          (fun p => pass1 p.1 && lucky s p.2) := by funext p; simp
      rw [e,gateCount,pairSize,word]
      have k : (2:Nat)^129 * 2^46 = 2^64 * 2^111 := by decide
      calc 2^129 * ((work.filter pass1).length * ((arr rs 35).filter (lucky s)).length)
          ≤ 2^129 * (2^46 * ((arr rs 35).filter (lucky s)).length) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gate1)
        _ = 2^64 * (2^111 * ((arr rs 35).filter (lucky s)).length) := by
            rw [← Nat.mul_assoc,← Nat.mul_assoc,k]
        _ ≤ 2^64 * (arr rs 35).length := Nat.mul_le_mul_left _ qs
    · have e : (pairs work (arr rs 35)).filter
          (fun p => !true && (pass1 p.1 && lucky s p.2)) = [] :=
        List.filter_eq_nil_iff.mpr (fun p _ => by simp)
      rw [e]
      simp
  · intro s _ p1 hp1
    have ht := (pairMem _ _ p1 hp1).2
    have tl := (arrMem rs 35 p1.2 ht).1
    cases lb : lucky s p1.2
    · have hm : (switchEqs N code W0 c0 2 fv s (cl s) p1.2).length = 1+2+35 := by
        rw [switchLen,tl]
      have bs := batchStep N code cs W0 c0 2 fv opens dom nd sz s (cl s) p1.2 (1+2+35) hm lb
      have e : (fun p2 : U × List K => pass2 p2.1 && (!false && pass s p1.2 p2.2)) =
          (fun p2 => pass2 p2.1 && pass s p1.2 p2.2) := by funext p; simp
      rw [e,gateCount,pairSize,word,tupleSize,sz]
      have k : q * (2^55 * (2^9 * q^37)) = 2^64 * q^(1+2+35) := by
        rw [show (1+2+35 : Nat) = 37+1 from rfl,Nat.pow_succ,
          show (2:Nat)^64 = 2^55 * 2^9 by decide]
        ac_rfl
      have c : ((tuples dom (1+2+35)).filter (pass s p1.2)).length ≤ 2^9 * q^37 :=
        Nat.le_trans bs (Nat.mul_le_mul_right _ cap)
      calc q * ((work.filter pass2).length *
            ((tuples dom (1+2+35)).filter (pass s p1.2)).length)
          ≤ q * (2^55 * (2^9 * q^37)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul gate2 c)
        _ = 2^64 * q^(1+2+35) := k
    · have e : (pairs work (tuples dom (1+2+35))).filter
          (fun p2 => pass2 p2.1 && (!true && pass s p1.2 p2.2)) = [] :=
        List.filter_eq_nil_iff.mpr (fun p _ => by simp)
      rw [e]
      simp

/-- `switchRounds` as one inequality: the part of the tapes on which the
second level does not start doomed is at most
`2^-206 + 2^-129 + 1/q`, in the order of the messages. -/
theorem switchSum {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^46) (gate2 : (work.filter pass2).length ≤ 2^55)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (poly : Separates N code) (cap : cs.length ≤ 2^9)
    (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (ag : (Fin N → K) → K → Bool)
    (far : ∀ u, dot u W0 (List.finRange N) = c0 → sumN rs (fun r => bit (ag u r)) < a+4*64)
    (link : ∀ u r, opens r = true → ev N code u r = fv r → ag u r = true)
    (cl : List K → Fin 2 → K) :
    let tapes := pairs (tuples dom 2)
      (pairs (pairs work (arr rs 35)) (pairs work (tuples dom (1+2+35))))
    let event := fun t : List K × (U × List K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        passB N code cs W0 c0 2 fv opens t.1 (cl t.1) t.2.1.2 t.2.2.2
    2^206 * 2^129 * q * (tapes.filter event).length ≤
      (2^129 * q + 2^206 * q + 2^206 * 2^129) * tapes.length := by
  intro tapes event
  obtain ⟨e1,e2,e3,le,h1,h2,h3⟩ := switchRounds N code cs W0 c0 fv opens work pass1 pass2
    word gate1 gate2 dom nd sz poly cap rs dr nr ag far link cl
  exact Fold15Rounds.threeSum (2^206) (2^129) q e1 e2 e3 _ _ le h1 h2 h3
#print axioms switchRounds
#print axioms switchSum
end Rounds

section LastFold
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]
variable (N : Nat) (code : List K)

omit [IsCharP K 2] in
/-- After the last fold a message has one lane, and the row of the first
code at a point is the message's value there. -/
theorem encodedOne (lanes dl : Nat) (geometry : geometry5 N 1 lanes dl)
    (u : Fin N → K) (r : K) (l : Fin 1) : encoded N 1 code u r l = ev N code u r := by
  rcases geometry with ⟨_,h,_,_⟩|⟨_,h,_,_⟩|⟨_,h,_,_⟩|⟨rfl,_,_,_⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · unfold encoded ev
    congr 1
    funext i
    have hl := Fin.fin_one_eq_zero l
    subst hl
    simp [laneVec]

omit [IsCharP K 2] in
/-- The total word: a queried row whose folded value the message has is
a row of the message's agreement after the last fold. -/
theorem totalLink (lanes dl : Nat) (geometry : geometry5 N 1 lanes dl)
    (recv delta : K → Fin 1 → K) (x : K) (u : Fin N → K) (r : K)
    (h : ev N code u r = lin (recv r) (delta r) x 0) :
    Fold15Rounds.hitRow N 1 code recv delta x u r = true := by
  unfold Fold15Rounds.hitRow nearRow
  apply (eqSame _ _).mpr
  funext l
  rw [encodedOne N code lanes dl geometry u r l,Fin.fin_one_eq_zero l]
  exact h

omit [IsCharP K 2] in
/-- The partial word of `Fold15Erasures`: under extraction, an opened
row whose folded value the message has is a defined agreeing row. -/
theorem erasedLink (lanes dl : Nat) (geometry : geometry5 N 1 lanes dl)
    (defined : K → Bool) (recv delta : K → Fin 1 → K)
    (opened : K → (Fin 1 → K) → (Fin 1 → K) → Prop)
    (extracts : Extracts defined recv delta opened)
    (x : K) (u : Fin N → K) (r : K) (v dv : Fin 1 → K) (op : opened r v dv)
    (h : ev N code u r = lin v dv x 0) :
    erasedHit N 1 code defined recv delta x u r = true := by
  apply openedHit N 1 code defined recv delta opened extracts x u r v dv op
  funext l
  rw [encodedOne N code lanes dl geometry u r l,Fin.fin_one_eq_zero l]
  exact h

omit [IsCharP K 2] in
/-- The first level's state after the weights of its last fold, as the
switch reads it: a message that passes the last batched equation agrees
with the folded word on fewer than `a + 256` rows. -/
theorem farOfDoomed3 (lanes : Nat) (deep rs : List K) (recv delta : K → Fin 1 → K)
    (w d : Fin N → K) (target : K) (s : List K) (responses diff : Fin 6 → K)
    (constant square x : K) (gs : List K)
    (doomed : Fold15Rounds.Doomed3 N 1 lanes code deep rs recv delta w d target 3
      s responses diff constant square x gs) (u : Fin N → K)
    (eq : dot u (combine (Fold15Rounds.eqsAt N lanes deep w d target s responses diff
        constant square x) gs).1 (List.finRange N) =
      (combine (Fold15Rounds.eqsAt N lanes deep w d target s responses diff
        constant square x) gs).2) :
    sumN rs (fun r => bit (Fold15Rounds.hitRow N 1 code recv delta x u r)) < a+4*64 := by
  apply Nat.lt_of_not_le
  intro h
  exact doomed ⟨u,eq,h⟩

/-- The switch after the fourth fold of `Fold15Rounds`, for the total
word. `Doomed3` of fold 3 with one lane, the pins, the rows and the
weights of the switch: the second level starts doomed (no member of its
list `cs` passes the claim batched from the last fold's equation, the
pins and the queried rows) except on `2^-206 + 2^-129 + 1/q` of the
tapes. -/
theorem switchAfterLastFold [DecidableEq K] {U : Type} (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^46) (gate2 : (work.filter pass2).length ≤ 2^55)
    (lanes : Nat) (deep : List K) (geometry : geometry5 N 1 lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (cs : List (Fin N → K)) (cap : cs.length ≤ 2^9)
    (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (recv delta : K → Fin 1 → K) (w d : Fin N → K) (target : K)
    (s6 : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs6 : List K)
    (doomed : Fold15Rounds.Doomed3 N 1 lanes code deep rs recv delta w d target 3
      s6 responses diff constant square x gs6)
    (cl : List K → Fin 2 → K) :
    let last := combine (Fold15Rounds.eqsAt N lanes deep w d target s6 responses diff
      constant square x) gs6
    let tapes := pairs (tuples dom 2)
      (pairs (pairs work (arr rs 35)) (pairs work (tuples dom (1+2+35))))
    let event := fun t : List K × (U × List K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        passB N code cs last.1 last.2 2 (fun r => lin (recv r) (delta r) x 0)
          (fun _ => true) t.1 (cl t.1) t.2.1.2 t.2.2.2
    2^206 * 2^129 * q * (tapes.filter event).length ≤
      (2^129 * q + 2^206 * q + 2^206 * 2^129) * tapes.length := by
  intro last
  exact switchSum N code cs last.1 last.2 (fun r => lin (recv r) (delta r) x 0) (fun _ => true)
    work pass1 pass2 word gate1 gate2 dom nd sz
    (separates N code lanes deep.length geometry nc depth dom nd sz) cap rs dr nr
    (Fold15Rounds.hitRow N 1 code recv delta x)
    (fun u eq => farOfDoomed3 N code lanes deep rs recv delta w d target s6 responses diff
      constant square x gs6 doomed u eq)
    (fun u r _ h => totalLink N code lanes deep.length geometry recv delta x u r h) cl
#print axioms encodedOne
#print axioms erasedLink
#print axioms switchAfterLastFold
end LastFold

section Numbers
/-- The second level's figures that the switch uses, at the fixture
(lane degree 399, agreement 7,360, list 455) and at the 5×5 key on main
(394, 7,315, 454): the lists fit 2^9, two pins fit `binding_samples`,
and the gates are the Rust's 18 and 9 bits of a 64-bit word. -/
theorem numbers :
    455 ≤ 2^9 ∧ 454 ≤ 2^9 ∧ (128 + 2*9 + (128-13) - 1) / (128-13) = 2 ∧
    2^64 / 2^18 = 2^46 ∧ 2^64 / 2^9 = 2^55 ∧ 1+2+35 = 38 ∧
    2^9 * 2^9 * (2^16)^2 * 2^206 = q^2 ∧ 2^129 * 2^46 = 2^64 * 2^111 := by decide
end Numbers

end Fold15Switch
