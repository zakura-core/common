/-
OracleRounds • Lean 4.24.0 • Std only
Run lean -DwarningAsError=true OracleRounds.lean

An adaptive adversary against a lazily sampled random oracle, in counting
form: finite lists and natural numbers, no measure theory.

The model
* An oracle point `p : P` is everything that is hashed to get an answer:
  in a Fiat-Shamir transcript, the whole prefix, with the prover's
  messages and the earlier challenges as they were absorbed. So whether an
  answer is an error at a point is a test `bad p a` on the point and its
  own answer. Nothing else enters: the earlier answers that matter are
  part of the point.
* Answers are uniform on a finite list `ans`. A tape is a sequence of
  answers. The oracle is sampled lazily: the first time a point is asked
  it takes the next answer of the tape, and the memo keeps it. Asking a
  point again returns the memo's answer and takes nothing from the tape.
  That is what "fresh" means here: each point is answered once.
* A strategy is a decision tree `Strat`: it stops, or asks a point and
  goes on with the answer. Its points and its stopping depend on every
  answer it has seen, so the prover's messages and all adaptivity are in
  the tree. Nothing is assumed about the order of its points.

Proved
* `oracleCost`     the tapes on which the memo ends with an error are at
                   most the sum, over tapes, of `e p` over the points
                   first asked on that tape, where `e p / c` bounds the
                   errors at `p`. This is the union bound over the first
                   error; the answers are not assumed independent of the
                   points, which follow from earlier answers.
* `oracleMax`      a strategy of at most `T` asks: at most `T * E / c` of
                   the tapes, where `E` bounds every `e p`.
* `oracleRounds3`  three kinds of point with errors `e1 e2 e3`: at most
                   `(t1 e1 + t2 e2 + t3 e3) / c`, where the strategy asks
                   at most `ti` fresh points of kind `i` on any tape.
* `gateCount`, `gateBound`
                   a point answered by a work word and a challenge that
                   are independent: the answers whose word passes and
                   whose challenge is an error are the product of the
                   two counts, so a `2^-w` gate and `k / n` errors give
                   `k / (2^w n)`.
* `Sided`, `sidedMax`
                   the same point asked a side at a time. The strategy
                   asks for the work word or for the challenge of an
                   attempt, in either order, at different times, or one
                   of them only, and continues on that side alone. Each
                   attempt still costs one tape answer, and the bound per
                   attempt is the product.

What the work gate does and does not give. The bound is per ATTEMPT, an
attempt being a point of the transcript together with its nonce. The
challenge of an attempt is the answer at a point that contains the nonce,
so another nonce is another attempt with another challenge. A strategy
that looks at challenges first and asks for the work word of the lucky
ones only is covered: a lucky challenge has one work word, which passes
on a `2^-w` part. Counted in oracle queries the bound is the same, since
a query touches at most one new attempt. If the challenge did not depend
on the nonce, the gate would give nothing against the number of queries:
a lucky challenge could then be kept and nonces tried until one passed.

Outside this file
* That the two sides of an attempt, sampled together when the attempt is
  first touched, are distributed as two lazily sampled oracle answers.
  They are: an answer not yet asked is uniform and independent of what
  has been seen. `Sided` states it as the model instead of proving it.
* Collisions of the hash, which would make two transcripts one point.
* The verifier's own queries. A proof may use a point the strategy never
  asked; the verifier asks it then, and it counts as one more ask.
-/
import Std

namespace OracleRounds
variable {A B P U V : Type}

def sumN (l : List A) (f : A → Nat) : Nat := (l.map f).sum

theorem sumCons (x : A) (l : List A) (f : A → Nat) : sumN (x::l) f = f x + sumN l f := rfl

theorem sumAdd (l : List A) (f g : A → Nat) :
    sumN l (fun x => f x + g x) = sumN l f + sumN l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sumCons,ih]; omega

theorem sumLe (l : List A) (f g : A → Nat) (h : ∀ x ∈ l, f x ≤ g x) : sumN l f ≤ sumN l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have u := ih (fun y hy => h y (by simp [hy]))
    have v := h x (by simp)
    simp only [sumCons]
    omega

theorem sumConst (l : List A) (b : Nat) : sumN l (fun _ => b) = l.length * b := by
  induction l with
  | nil => simp [sumN]
  | cons x l ih => simp only [sumCons,ih,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem sumScale (l : List A) (f : A → Nat) (c : Nat) :
    sumN l (fun x => c * f x) = c * sumN l f := by
  induction l with
  | nil => simp [sumN]
  | cons x l ih => simp only [sumCons,ih,Nat.mul_add]

theorem sumAppend (l m : List A) (f : A → Nat) : sumN (l ++ m) f = sumN l f + sumN m f := by
  induction l with
  | nil => simp [sumN]
  | cons x l ih => simp only [List.cons_append,sumCons,ih]; omega

theorem sumMap (l : List B) (h : B → A) (f : A → Nat) :
    sumN (l.map h) f = sumN l (fun x => f (h x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,sumCons,ih]

theorem filterAll (l : List A) : (l.filter (fun _ => true)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp

theorem filterNone (l : List A) : (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp

/-- The sequences of length `n` over `xs`: the tapes. -/
def seqs (xs : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => xs.flatMap (fun a => (seqs xs n).map (fun t => a::t))

theorem flatLen (xs : List A) (f : A → List B) :
    (xs.flatMap f).length = sumN xs (fun a => (f a).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,sumCons]

theorem seqsLen (xs : List A) (n : Nat) : (seqs xs n).length = xs.length^n := by
  induction n with
  | zero => simp [seqs]
  | succ n ih =>
    rw [seqs,flatLen]
    simp only [List.length_map,ih]
    rw [sumConst,Nat.pow_succ,Nat.mul_comm]

/-- Tapes one longer, counted by their first answer. -/
theorem seqsFilter (xs : List A) (n : Nat) (f : List A → Bool) :
    ((seqs xs (n+1)).filter f).length =
      sumN xs (fun a => ((seqs xs n).filter (fun t => f (a::t))).length) := by
  rw [seqs]
  generalize seqs xs n = ts
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,sumCons,List.filter_map,
      List.length_map]
    rfl

theorem seqsSum (xs : List A) (n : Nat) (g : List A → Nat) :
    sumN (seqs xs (n+1)) g = sumN xs (fun a => sumN (seqs xs n) (fun t => g (a::t))) := by
  rw [seqs]
  generalize seqs xs n = ts
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,sumAppend,sumCons,ih,sumMap]

/-- An adaptive strategy: stop, or ask a point and go on with the answer. -/
inductive Strat (P A : Type) where
  | done : Strat P A
  | ask : P → (A → Strat P A) → Strat P A

/-- The memo's answer at a point. -/
def look [DecidableEq P] : List (P × A) → P → Option A
  | [], _ => none
  | (r,a)::m, p => if r = p then some a else look m p

/-- One ask of a run: a point of the memo is answered from it, a new point
takes the next answer of the tape, and a tape that has run out ends the
run. `go` is the rest of the run after the answer. -/
def stepRun (o : Option A) (memo : List (P × A)) (tape : List A) (p : P)
    (go : A → List (P × A) → List A → List (P × A)) : List (P × A) :=
  match o, tape with
  | some a, _ => go a memo tape
  | none, [] => memo
  | none, a::rest => go a ((p,a)::memo) rest

/-- Run a strategy on a tape from a memo and return the memo at the end. -/
def run [DecidableEq P] : Strat P A → List (P × A) → List A → List (P × A)
  | .done => fun memo _ => memo
  | .ask p k => fun memo tape => stepRun (look memo p) memo tape p (fun a => run (k a))

/-- One ask of the cost of a run. -/
def stepCost (o : Option A) (memo : List (P × A)) (tape : List A) (p : P) (ep : Nat)
    (go : A → List (P × A) → List A → Nat) : Nat :=
  match o, tape with
  | some a, _ => go a memo tape
  | none, [] => 0
  | none, a::rest => ep + go a ((p,a)::memo) rest

/-- The sum of `e p` over the points that a run asks for the first time. -/
def cost [DecidableEq P] (e : P → Nat) : Strat P A → List (P × A) → List A → Nat
  | .done => fun _ _ => 0
  | .ask p k => fun memo tape => stepCost (look memo p) memo tape p (e p) (fun a => cost e (k a))

theorem runSome [DecidableEq P] (p : P) (k : A → Strat P A) (memo : List (P × A))
    (tape : List A) (a : A) (h : look memo p = some a) :
    run (.ask p k) memo tape = run (k a) memo tape := by
  simp only [run,stepRun,h]

theorem runNil [DecidableEq P] (p : P) (k : A → Strat P A) (memo : List (P × A))
    (h : look memo p = none) : run (.ask p k) memo [] = memo := by
  simp only [run,stepRun,h]

theorem runCons [DecidableEq P] (p : P) (k : A → Strat P A) (memo : List (P × A))
    (a : A) (rest : List A) (h : look memo p = none) :
    run (.ask p k) memo (a::rest) = run (k a) ((p,a)::memo) rest := by
  simp only [run,stepRun,h]

theorem costSome [DecidableEq P] (e : P → Nat) (p : P) (k : A → Strat P A)
    (memo : List (P × A)) (tape : List A) (a : A) (h : look memo p = some a) :
    cost e (.ask p k) memo tape = cost e (k a) memo tape := by
  simp only [cost,stepCost,h]

theorem costNil [DecidableEq P] (e : P → Nat) (p : P) (k : A → Strat P A)
    (memo : List (P × A)) (h : look memo p = none) : cost e (.ask p k) memo [] = 0 := by
  simp only [cost,stepCost,h]

theorem costCons [DecidableEq P] (e : P → Nat) (p : P) (k : A → Strat P A)
    (memo : List (P × A)) (a : A) (rest : List A) (h : look memo p = none) :
    cost e (.ask p k) memo (a::rest) = e p + cost e (k a) ((p,a)::memo) rest := by
  simp only [cost,stepCost,h]

/-- A tape of `seqs xs n` holds answers of `xs` only. -/
theorem seqsMem (xs : List A) (n : Nat) (t : List A) (h : t ∈ seqs xs n) : ∀ a ∈ t, a ∈ xs := by
  induction n generalizing t with
  | zero =>
    simp only [seqs,List.mem_singleton] at h
    subst h
    intro a ha
    cases ha
  | succ n ih =>
    simp only [seqs,List.mem_flatMap,List.mem_map] at h
    obtain ⟨x,hx,u,hu,rfl⟩ := h
    intro a ha
    cases List.mem_cons.mp ha with
    | inl e => exact e ▸ hx
    | inr m => exact ih u hu a m

/-- Every answer in the memo at the end was in it at the start or came
from the tape. -/
theorem runAns [DecidableEq P] (Q : A → Prop) (s : Strat P A) (memo : List (P × A))
    (tape : List A) (hm : ∀ pa ∈ memo, Q pa.2) (ht : ∀ a ∈ tape, Q a) :
    ∀ pa ∈ run s memo tape, Q pa.2 := by
  induction s generalizing memo tape with
  | done => exact hm
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      rw [runSome p k memo tape a hl]
      exact ih a memo tape hm ht
    | none =>
      cases tape with
      | nil =>
        rw [runNil p k memo hl]
        exact hm
      | cons a rest =>
        rw [runCons p k memo a rest hl]
        apply ih a ((p,a)::memo) rest
        · intro pa hpa
          cases List.mem_cons.mp hpa with
          | inl e => exact e ▸ ht a (by simp)
          | inr m => exact hm pa m
        · intro b hb
          exact ht b (by simp [hb])

/-- Some answered point of the memo has an answer that is an error. -/
def hasBad (bad : P → A → Bool) (memo : List (P × A)) : Bool :=
  memo.any (fun pa => bad pa.1 pa.2)

/-- A strategy that asks at most `t` times on every path, repeats included. -/
inductive Within : Strat P A → Nat → Prop where
  | done (t : Nat) : Within .done t
  | ask (p : P) (k : A → Strat P A) (t : Nat) : (∀ a, Within (k a) t) → Within (.ask p k) (t+1)

set_option linter.unusedSimpArgs false in
theorem indicator (xs : List A) (b : A → Bool) (hb : Bool) (x : Nat) :
    sumN xs (fun a => if (b a || hb) = true then x else 0) ≤
      (if hb = true then xs.length * x else 0) + (xs.filter b).length * x := by
  induction xs with
  | nil => cases hb <;> simp [sumN]
  | cons y ys ih =>
    rw [sumCons]
    cases hy : b y <;> cases hb <;>
      simp only [hy,List.filter_cons,List.length_cons,Bool.or_false,Bool.or_true,Bool.false_or,
        Bool.true_or,if_true,if_false,Nat.add_mul,Nat.one_mul,Nat.zero_add,Bool.false_eq_true,
        reduceIte] at ih ⊢ <;> omega

/-- The union bound over the first error. `c * (errors at p) ≤ e p *
(answers)` at every point. Start from any memo. Then `c` times the tapes
that end with an error is at most `c` times all tapes if the memo has an
error already, plus the sum over tapes of the cost of the run. -/
theorem oracleFrom [DecidableEq P] (ans : List A) (bad : P → A → Bool) (c : Nat) (e : P → Nat)
    (bound : ∀ p, c * (ans.filter (bad p)).length ≤ e p * ans.length)
    (s : Strat P A) (memo : List (P × A)) (n : Nat) :
    c * ((seqs ans n).filter (fun t => hasBad bad (run s memo t))).length ≤
      (if hasBad bad memo = true then c * ans.length^n else 0) +
        sumN (seqs ans n) (fun t => cost e s memo t) := by
  induction s generalizing memo n with
  | done =>
    have e1 : (fun t : List A => hasBad bad (run .done memo t)) = fun _ => hasBad bad memo := rfl
    have e2 : (fun t : List A => cost e .done memo t) = fun _ => 0 := rfl
    rw [e1,e2,sumConst]
    cases h : hasBad bad memo
    · rw [filterNone]
      simp
    · rw [filterAll,seqsLen]
      simp
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      have e1 : (fun t : List A => hasBad bad (run (.ask p k) memo t)) =
          fun t => hasBad bad (run (k a) memo t) :=
        funext (fun t => by rw [runSome p k memo t a hl])
      have e2 : (fun t : List A => cost e (.ask p k) memo t) = fun t => cost e (k a) memo t :=
        funext (fun t => by rw [costSome e p k memo t a hl])
      rw [e1,e2]
      exact ih a memo n
    | none =>
      cases n with
      | zero =>
        have r0 := runNil p k memo hl
        have c0 := costNil e p k memo hl
        simp only [seqs,List.filter_cons,List.filter_nil,sumCons,Nat.pow_zero,Nat.mul_one,r0,c0]
        cases h : hasBad bad memo <;> simp [sumN]
      | succ n =>
        rw [seqsFilter,seqsSum,← sumScale]
        have e1 : (fun a => c * ((seqs ans n).filter
            (fun t => hasBad bad (run (.ask p k) memo (a::t)))).length) =
            fun a => c * ((seqs ans n).filter
              (fun t => hasBad bad (run (k a) ((p,a)::memo) t))).length :=
          funext (fun a => by
            have i : (fun t : List A => hasBad bad (run (.ask p k) memo (a::t))) =
                fun t => hasBad bad (run (k a) ((p,a)::memo) t) :=
              funext (fun t => by rw [runCons p k memo a t hl])
            rw [i])
        have e2 : (fun a => sumN (seqs ans n) (fun t => cost e (.ask p k) memo (a::t))) =
            fun a => sumN (seqs ans n) (fun t => e p + cost e (k a) ((p,a)::memo) t) :=
          funext (fun a => by
            have i : (fun t : List A => cost e (.ask p k) memo (a::t)) =
                fun t => e p + cost e (k a) ((p,a)::memo) t :=
              funext (fun t => by rw [costCons e p k memo a t hl])
            rw [i])
        rw [e1,e2]
        have each : ∀ a ∈ ans,
            c * ((seqs ans n).filter (fun t => hasBad bad (run (k a) ((p,a)::memo) t))).length ≤
              (if (bad p a || hasBad bad memo) = true then c * ans.length^n else 0) +
                sumN (seqs ans n) (fun t => cost e (k a) ((p,a)::memo) t) := by
          intro a _
          have t := ih a ((p,a)::memo) n
          have hb : hasBad bad ((p,a)::memo) = (bad p a || hasBad bad memo) := by
            simp [hasBad]
          rw [hb] at t
          exact t
        have total := sumLe ans _ _ each
        rw [sumAdd] at total
        have ind := indicator ans (bad p) (hasBad bad memo) (c * ans.length^n)
        have b := Nat.mul_le_mul_right (ans.length^n) (bound p)
        have split : sumN ans (fun a => sumN (seqs ans n)
            (fun t => e p + cost e (k a) ((p,a)::memo) t)) =
            ans.length * (ans.length^n * e p) +
              sumN ans (fun a => sumN (seqs ans n) (fun t => cost e (k a) ((p,a)::memo) t)) := by
          have inner : (fun a => sumN (seqs ans n)
              (fun t => e p + cost e (k a) ((p,a)::memo) t)) =
              fun a => ans.length^n * e p +
                sumN (seqs ans n) (fun t => cost e (k a) ((p,a)::memo) t) :=
            funext (fun a => by rw [sumAdd,sumConst,seqsLen])
          rw [inner,sumAdd,sumConst]
        rw [split]
        have e3 : (ans.filter (bad p)).length * (c * ans.length^n) =
            c * (ans.filter (bad p)).length * ans.length^n := by
          rw [Nat.mul_left_comm,Nat.mul_assoc]
        have e4 : e p * ans.length * ans.length^n = ans.length * (ans.length^n * e p) := by
          rw [Nat.mul_comm (e p),Nat.mul_assoc,Nat.mul_comm (e p)]
        have e5 : ans.length * (c * ans.length^n) = c * ans.length^(n+1) := by
          rw [Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm (ans.length^n)]
        rw [e3] at ind
        rw [e4] at b
        rw [e5] at ind
        cases h : hasBad bad memo
        · simp [h] at ind total ⊢
          omega
        · simp [h] at ind total ⊢
          omega

/-- From the empty memo: the tapes on which a run ends with an error,
against the cost of the run summed over the tapes. The cost is the finer
count: each first-asked point adds its own `e p`. -/
theorem oracleCost [DecidableEq P] (ans : List A) (bad : P → A → Bool) (c : Nat) (e : P → Nat)
    (bound : ∀ p, c * (ans.filter (bad p)).length ≤ e p * ans.length)
    (s : Strat P A) (n : Nat) :
    c * ((seqs ans n).filter (fun t => hasBad bad (run s [] t))).length ≤
      sumN (seqs ans n) (fun t => cost e s [] t) := by
  have t := oracleFrom ans bad c e bound s [] n
  simpa [hasBad] using t

theorem costMono [DecidableEq P] (e f : P → Nat) (h : ∀ p, e p ≤ f p)
    (s : Strat P A) (memo : List (P × A)) (tape : List A) :
    cost e s memo tape ≤ cost f s memo tape := by
  induction s generalizing memo tape with
  | done => exact Nat.le_refl _
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      rw [costSome e p k memo tape a hl,costSome f p k memo tape a hl]
      exact ih a memo tape
    | none =>
      cases tape with
      | nil =>
        rw [costNil e p k memo hl,costNil f p k memo hl]
        exact Nat.le_refl _
      | cons a rest =>
        have t := ih a ((p,a)::memo) rest
        have u := h p
        rw [costCons e p k memo a rest hl,costCons f p k memo a rest hl]
        omega

theorem costAdd [DecidableEq P] (e f : P → Nat)
    (s : Strat P A) (memo : List (P × A)) (tape : List A) :
    cost (fun p => e p + f p) s memo tape = cost e s memo tape + cost f s memo tape := by
  induction s generalizing memo tape with
  | done => rfl
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      rw [costSome _ p k memo tape a hl,costSome e p k memo tape a hl,
        costSome f p k memo tape a hl]
      exact ih a memo tape
    | none =>
      cases tape with
      | nil => rw [costNil _ p k memo hl,costNil e p k memo hl,costNil f p k memo hl]
      | cons a rest =>
        have t := ih a ((p,a)::memo) rest
        rw [costCons _ p k memo a rest hl,costCons e p k memo a rest hl,
          costCons f p k memo a rest hl,t]
        omega

theorem costScale [DecidableEq P] (e : P → Nat) (b : Nat)
    (s : Strat P A) (memo : List (P × A)) (tape : List A) :
    cost (fun p => b * e p) s memo tape = b * cost e s memo tape := by
  induction s generalizing memo tape with
  | done => rfl
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      rw [costSome _ p k memo tape a hl,costSome e p k memo tape a hl]
      exact ih a memo tape
    | none =>
      cases tape with
      | nil => rw [costNil _ p k memo hl,costNil e p k memo hl,Nat.mul_zero]
      | cons a rest =>
        have t := ih a ((p,a)::memo) rest
        rw [costCons _ p k memo a rest hl,costCons e p k memo a rest hl,t,Nat.mul_add]

/-- A strategy of at most `t` asks costs at most `t` times the largest
`e p`. Repeated points cost nothing, so this is not tight for them. -/
theorem costWithin [DecidableEq P] (e : P → Nat) (E : Nat) (h : ∀ p, e p ≤ E)
    (s : Strat P A) (t : Nat) (w : Within s t) (memo : List (P × A)) (tape : List A) :
    cost e s memo tape ≤ t * E := by
  induction w generalizing memo tape with
  | done t => exact Nat.zero_le _
  | ask p k t _ ih =>
    cases hl : look memo p with
    | some a =>
      have u := ih a memo tape
      rw [costSome e p k memo tape a hl,Nat.add_mul,Nat.one_mul]
      omega
    | none =>
      cases tape with
      | nil =>
        rw [costNil e p k memo hl]
        exact Nat.zero_le _
      | cons a rest =>
        have u := ih a ((p,a)::memo) rest
        have v := h p
        rw [costCons e p k memo a rest hl,Nat.add_mul,Nat.one_mul]
        omega

/-- At most `T` asks, each point with errors at most `E / c` of the
answers: the tapes that end with an error are at most `T * E / c` of all
tapes. Tapes of any length `n`; with `n = T` no run is cut short. -/
theorem oracleMax [DecidableEq P] (ans : List A) (bad : P → A → Bool) (c E : Nat)
    (bound : ∀ p, c * (ans.filter (bad p)).length ≤ E * ans.length)
    (s : Strat P A) (T : Nat) (w : Within s T) (n : Nat) :
    c * ((seqs ans n).filter (fun t => hasBad bad (run s [] t))).length ≤
      T * E * (seqs ans n).length := by
  have t := oracleCost ans bad c (fun _ => E) bound s n
  have u := sumLe (seqs ans n) _ (fun _ => T * E)
    (fun tape _ => costWithin (fun _ => E) E (fun _ => Nat.le_refl _) s T w [] tape)
  rw [sumConst] at u
  rw [Nat.mul_comm (T*E)]
  exact Nat.le_trans t u

/-- Three kinds of point. `kind p` is 0, 1 or anything else, with errors
at most `e1 / c`, `e2 / c`, `e3 / c`. If on every tape the run first asks
at most `t1`, `t2`, `t3` points of each kind, the tapes that end with an
error are at most `(t1 e1 + t2 e2 + t3 e3) / c` of all tapes. -/
theorem oracleRounds3 [DecidableEq P] (ans : List A) (bad : P → A → Bool) (c : Nat)
    (kind : P → Nat) (e1 e2 e3 : Nat)
    (bound : ∀ p, c * (ans.filter (bad p)).length ≤
      (if kind p = 0 then e1 else if kind p = 1 then e2 else e3) * ans.length)
    (s : Strat P A) (n : Nat) (t1 t2 t3 : Nat)
    (asks1 : ∀ t ∈ seqs ans n, cost (fun p => if kind p = 0 then 1 else 0) s [] t ≤ t1)
    (asks2 : ∀ t ∈ seqs ans n, cost (fun p => if kind p = 1 then 1 else 0) s [] t ≤ t2)
    (asks3 : ∀ t ∈ seqs ans n,
      cost (fun p => if kind p = 0 then 0 else if kind p = 1 then 0 else 1) s [] t ≤ t3) :
    c * ((seqs ans n).filter (fun t => hasBad bad (run s [] t))).length ≤
      (t1 * e1 + t2 * e2 + t3 * e3) * (seqs ans n).length := by
  have t := oracleCost ans bad c _ bound s n
  have each : ∀ tape ∈ seqs ans n,
      cost (fun p => if kind p = 0 then e1 else if kind p = 1 then e2 else e3) s [] tape ≤
        t1 * e1 + t2 * e2 + t3 * e3 := by
    intro tape ht
    have split : ∀ p, (if kind p = 0 then e1 else if kind p = 1 then e2 else e3) ≤
        e1 * (if kind p = 0 then 1 else 0) + (e2 * (if kind p = 1 then 1 else 0) +
          e3 * (if kind p = 0 then 0 else if kind p = 1 then 0 else 1)) := by
      intro p
      by_cases h0 : kind p = 0
      · simp [h0]
      · by_cases h1 : kind p = 1
        · simp [h1]
        · simp [h0,h1]
    have m := costMono _ _ split s [] tape
    rw [costAdd,costAdd,costScale,costScale,costScale] at m
    have a1 := Nat.mul_le_mul_left e1 (asks1 tape ht)
    have a2 := Nat.mul_le_mul_left e2 (asks2 tape ht)
    have a3 := Nat.mul_le_mul_left e3 (asks3 tape ht)
    rw [Nat.mul_comm t1,Nat.mul_comm t2,Nat.mul_comm t3]
    omega
  have u := sumLe (seqs ans n) _ (fun _ => t1 * e1 + t2 * e2 + t3 * e3) each
  rw [sumConst] at u
  rw [Nat.mul_comm (t1 * e1 + t2 * e2 + t3 * e3)]
  exact Nat.le_trans t u

/-! ### A work word and a challenge at one point -/

def pairs (xs : List A) (ys : List B) : List (A × B) := xs.flatMap fun x => ys.map fun y => (x,y)

theorem pairSize (xs : List A) (ys : List B) : (pairs xs ys).length = xs.length * ys.length := by
  rw [pairs,flatLen]
  simp only [List.length_map]
  rw [sumConst]

/-- The answers whose work word passes and whose challenge is an error
are the product of the two counts: the two are independent. -/
theorem gateCount (work : List U) (draw : List V) (pass : U → Bool) (err : V → Bool) :
    ((pairs work draw).filter (fun p => pass p.1 && err p.2)).length =
      (work.filter pass).length * (draw.filter err).length := by
  induction work with
  | nil => simp [pairs]
  | cons u us ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_map,List.length_map]
    have empty : draw.filter (fun _ => false) = [] := by simp [List.eq_nil_iff_forall_not_mem]
    cases h : pass u <;> simp [Function.comp_def,h,empty,Nat.add_mul,Nat.add_comm]

/-- A gate that passes at most a `1 / g` part of the words, and errors
that are at most `k / m` of the challenges, leave at most `k / (g m)` of
the answers. With `g = 2^w` this is `w` bits of work. -/
theorem gateBound (work : List U) (draw : List V) (pass : U → Bool) (err : V → Bool)
    (g m k : Nat) (gate : g * (work.filter pass).length ≤ work.length)
    (errors : m * (draw.filter err).length ≤ k * draw.length) :
    g * m * ((pairs work draw).filter (fun p => pass p.1 && err p.2)).length ≤
      k * (pairs work draw).length := by
  rw [gateCount,pairSize]
  have h := Nat.mul_le_mul gate errors
  have e1 : g * m * ((work.filter pass).length * (draw.filter err).length) =
      g * (work.filter pass).length * (m * (draw.filter err).length) := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm]
  have e2 : k * (work.length * draw.length) = work.length * (k * draw.length) := by
    simp only [Nat.mul_left_comm]
  rw [e1,e2]
  exact h

/-- A strategy that asks for one side of an attempt at a time: the work
word of the attempt at `p`, or its challenge. It goes on with that side
alone. -/
inductive Sided (P U V : Type) where
  | done : Sided P U V
  | work : P → (U → Sided P U V) → Sided P U V
  | chal : P → (V → Sided P U V) → Sided P U V

/-- The sided strategy against the oracle whose answer at an attempt is
the pair. The first ask of either side of an attempt takes one pair from
the tape and shows the side that was asked. The other side stays hidden
until it is asked, and is then read from the memo. -/
def Sided.joint : Sided P U V → Strat P (U × V)
  | .done => .done
  | .work p k => .ask p (fun a => (k a.1).joint)
  | .chal p k => .ask p (fun a => (k a.2).joint)

/-- At most `t` asks of either side on every path. -/
inductive Sided.Within : Sided P U V → Nat → Prop where
  | done (t : Nat) : Sided.Within .done t
  | work (p : P) (k : U → Sided P U V) (t : Nat) :
      (∀ u, Sided.Within (k u) t) → Sided.Within (.work p k) (t+1)
  | chal (p : P) (k : V → Sided P U V) (t : Nat) :
      (∀ v, Sided.Within (k v) t) → Sided.Within (.chal p k) (t+1)

theorem Sided.jointWithin (s : Sided P U V) (t : Nat) (w : Sided.Within s t) :
    OracleRounds.Within s.joint t := by
  induction w with
  | done t => exact .done t
  | work p k t _ ih => exact .ask p _ t (fun a => ih a.1)
  | chal p k t _ ih => exact .ask p _ t (fun a => ih a.2)

/-- Work-gated challenges asked a side at a time. An attempt is an error
when its work word passes and its challenge is an error at its point.
The gate passes at most `1 / g` of the words, and at every point at most
`k / m` of the challenges are errors. A strategy of at most `T` asks, of
either side, in any order, ends with an attempt in error on at most
`T k / (g m)` of the tapes. The memo holds every attempt the strategy
touched, with both sides, whether or not it asked for both. -/
theorem sidedMax [DecidableEq P] (work : List U) (draw : List V) (pass : U → Bool)
    (err : P → V → Bool) (g m k : Nat)
    (gate : g * (work.filter pass).length ≤ work.length)
    (errors : ∀ p, m * (draw.filter (err p)).length ≤ k * draw.length)
    (s : Sided P U V) (T : Nat) (w : Sided.Within s T) (n : Nat) :
    g * m * ((seqs (pairs work draw) n).filter (fun t =>
      hasBad (fun p a => pass a.1 && err p a.2) (run s.joint [] t))).length ≤
      T * k * (seqs (pairs work draw) n).length :=
  oracleMax (pairs work draw) (fun p a => pass a.1 && err p a.2) (g * m) k
    (fun p => gateBound work draw pass (err p) g m k gate (errors p))
    s.joint T (Sided.jointWithin s T w) n

#print axioms runAns
#print axioms oracleFrom
#print axioms oracleCost
#print axioms oracleMax
#print axioms oracleRounds3
#print axioms gateCount
#print axioms gateBound
#print axioms sidedMax
end OracleRounds
