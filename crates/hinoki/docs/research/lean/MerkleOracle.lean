/-
MerkleOracle • Lean 4.24.0 • Std and OracleRounds only
Run LEAN_PATH=<dir of OracleRounds.olean> lean -DwarningAsError=true MerkleOracle.lean

Collisions, Merkle extraction and transcript chains for the adaptive
adversary of `OracleRounds`, in the same counting form.

The model
* One oracle with answers in `A` (digests), uniform on a list `ans`
  without repeats, of size `H`. A strategy is the decision tree of
  `OracleRounds`; a memo lists its (point, answer) entries newest first,
  so the memo at an earlier moment of a run is a tail of the memo at the
  end (`runExt`). The verifier's own asks are asks of the strategy.
* `mentions p` lists the answers written inside the point `p`: the two
  children of a tree node, the state a transcript step starts from, a root
  that a transcript absorbs. The caller supplies it and its largest
  length `μ`.
* A memo is `Clean` if no answer, when it was drawn, was equal to an
  earlier answer (a collision), to an answer mentioned by an earlier point
  (a value already written down, now hit), or to one its own point
  mentions. Every statement about trees and chains below is for clean
  memos and uses no probability.

Proved
* `memoFrom`, `memoMax`   the union bound of `OracleRounds.oracleFrom` for
                          errors that read the memo before the answer.
* `collisionBound`        tapes with two different asked points answered
                          alike: at most `T * T / H`.
* `preimageBound`         tapes with an asked point answered by a target
                          written in the point: at most `T / H`.
* `cleanBound`            tapes whose memo is not clean: at most
                          `T * (μ + (μ+1) * T) / H`.
* `cleanInj`, `cleanOlder`, `ageLt`
                          in a clean memo an answer has one point, and it
                          is older than every point that mentions it.
* `downOld`, `extraction` the memo is `ext ++ m0` and a point of the older
                          part `m0` mentions the root: every opening
                          accepted at the end is a path of `m0`. No entry
                          of it was added after `m0`, the leaf included.
* `downUnique`, `extUnique`
                          a clean memo has one leaf at each place of a
                          tree.
* `extractionBound`       the two with the count: extraction fails, for
                          some root and cut, on at most
                          `T * (μ + (μ+1) * T) / H` of the tapes.
* `reachUnique`           a transcript state in a clean memo determines
                          the list of items absorbed to reach it.

"The time the root is fixed" is the first moment a point that mentions the
root is in the memo: the transcript step that absorbs it, or any point
that carries it. Before that moment nothing in the memo names the root,
and a node asked later whose answer happens to be the root is not excluded
by cleanliness. From that moment on it is: the root is then a mentioned
answer. A root that no point ever mentions is not covered.

A leaf asked after the root is fixed, under internal nodes asked before,
is covered: the node above it is in `m0` and mentions the leaf's value, so
the leaf's entry must be in `m0` too (`downOld`, case of the empty path).

The verifier here checks one path, leaf upward (`up`, `Accepts`). The
Rust's `verify` checks a multiproof: it hashes the opened leaves and the
given siblings level by level to the root. Each opened leaf then has, in
the verifier's own computation, a chain of node hashes to the root, which
is an accepted single path with siblings read from the multiproof or from
the other opened leaves' chains. That reduction is a remark, not a
theorem here.

Outside this file
* That BLAKE2s with a personalization is this oracle. The leaf tag, the
  salted-leaf tag and the node tag make `leafP` and `nodeP` different
  points; nothing here needs leaves and nodes to differ, only each of
  `leafP`, `nodeP` to be injective.
* Salts: a salted leaf's row data `R` includes its salt.
* The finer collision count `T (T-1) / 2`; `T * T` is proved.
* A 256-bit digest gives a birthday bound and no more: with `H = 2^256`
  the fraction is about `3 T^2 / 2^256`, which is below `T / 2^128` only
  for `T` below about `2^126`.
-/
import Std
import OracleRounds

namespace MerkleOracle
open OracleRounds
variable {A P : Type}

/-! ## Errors that read the memo -/

/-- Some entry of the memo was an error when it was added: `step m p a`
tests the answer `a` of the new point `p` against the memo `m` before it.
The memo lists its entries newest first. -/
def anyStep (step : List (P × A) → P → A → Bool) : List (P × A) → Bool
  | [] => false
  | (p,a)::m => step m p a || anyStep step m

/-- The sum of `e m p` over the points that a run asks for the first time,
`m` being the memo when `p` is asked. -/
def costM [DecidableEq P] (e : List (P × A) → P → Nat) :
    Strat P A → List (P × A) → List A → Nat
  | .done => fun _ _ => 0
  | .ask p k => fun memo tape =>
      stepCost (look memo p) memo tape p (e memo p) (fun a => costM e (k a))

theorem costMSome [DecidableEq P] (e : List (P × A) → P → Nat) (p : P) (k : A → Strat P A)
    (memo : List (P × A)) (tape : List A) (a : A) (h : look memo p = some a) :
    costM e (.ask p k) memo tape = costM e (k a) memo tape := by
  simp only [costM,stepCost,h]

theorem costMNil [DecidableEq P] (e : List (P × A) → P → Nat) (p : P) (k : A → Strat P A)
    (memo : List (P × A)) (h : look memo p = none) : costM e (.ask p k) memo [] = 0 := by
  simp only [costM,stepCost,h]

theorem costMCons [DecidableEq P] (e : List (P × A) → P → Nat) (p : P) (k : A → Strat P A)
    (memo : List (P × A)) (a : A) (rest : List A) (h : look memo p = none) :
    costM e (.ask p k) memo (a::rest) = e memo p + costM e (k a) ((p,a)::memo) rest := by
  simp only [costM,stepCost,h]

/-- The union bound over the first error, for errors that read the memo.
`c * (errors at p after m) ≤ e m p * (answers)` at every memo and point. -/
theorem memoFrom [DecidableEq P] (ans : List A) (step : List (P × A) → P → A → Bool) (c : Nat)
    (e : List (P × A) → P → Nat)
    (bound : ∀ m p, c * (ans.filter (step m p)).length ≤ e m p * ans.length)
    (s : Strat P A) (memo : List (P × A)) (n : Nat) :
    c * ((seqs ans n).filter (fun t => anyStep step (run s memo t))).length ≤
      (if anyStep step memo = true then c * ans.length^n else 0) +
        sumN (seqs ans n) (fun t => costM e s memo t) := by
  induction s generalizing memo n with
  | done =>
    have e1 : (fun t : List A => anyStep step (run .done memo t)) = fun _ => anyStep step memo := rfl
    have e2 : (fun t : List A => costM e .done memo t) = fun _ => 0 := rfl
    rw [e1,e2,sumConst]
    cases h : anyStep step memo
    · rw [filterNone]
      simp
    · rw [filterAll,seqsLen]
      simp
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      have e1 : (fun t : List A => anyStep step (run (.ask p k) memo t)) =
          fun t => anyStep step (run (k a) memo t) :=
        funext (fun t => by rw [runSome p k memo t a hl])
      have e2 : (fun t : List A => costM e (.ask p k) memo t) = fun t => costM e (k a) memo t :=
        funext (fun t => by rw [costMSome e p k memo t a hl])
      rw [e1,e2]
      exact ih a memo n
    | none =>
      cases n with
      | zero =>
        have r0 := runNil p k memo hl
        have c0 := costMNil e p k memo hl
        simp only [seqs,List.filter_cons,List.filter_nil,sumCons,Nat.pow_zero,Nat.mul_one,r0,c0]
        cases h : anyStep step memo <;> simp [sumN]
      | succ n =>
        rw [seqsFilter,seqsSum,← sumScale]
        have e1 : (fun a => c * ((seqs ans n).filter
            (fun t => anyStep step (run (.ask p k) memo (a::t)))).length) =
            fun a => c * ((seqs ans n).filter
              (fun t => anyStep step (run (k a) ((p,a)::memo) t))).length :=
          funext (fun a => by
            have i : (fun t : List A => anyStep step (run (.ask p k) memo (a::t))) =
                fun t => anyStep step (run (k a) ((p,a)::memo) t) :=
              funext (fun t => by rw [runCons p k memo a t hl])
            rw [i])
        have e2 : (fun a => sumN (seqs ans n) (fun t => costM e (.ask p k) memo (a::t))) =
            fun a => sumN (seqs ans n) (fun t => e memo p + costM e (k a) ((p,a)::memo) t) :=
          funext (fun a => by
            have i : (fun t : List A => costM e (.ask p k) memo (a::t)) =
                fun t => e memo p + costM e (k a) ((p,a)::memo) t :=
              funext (fun t => by rw [costMCons e p k memo a t hl])
            rw [i])
        rw [e1,e2]
        have each : ∀ a ∈ ans,
            c * ((seqs ans n).filter (fun t => anyStep step (run (k a) ((p,a)::memo) t))).length ≤
              (if (step memo p a || anyStep step memo) = true then c * ans.length^n else 0) +
                sumN (seqs ans n) (fun t => costM e (k a) ((p,a)::memo) t) := by
          intro a _
          have t := ih a ((p,a)::memo) n
          have hb : anyStep step ((p,a)::memo) = (step memo p a || anyStep step memo) := rfl
          rw [hb] at t
          exact t
        have total := sumLe ans _ _ each
        rw [sumAdd] at total
        have ind := indicator ans (step memo p) (anyStep step memo) (c * ans.length^n)
        have b := Nat.mul_le_mul_right (ans.length^n) (bound memo p)
        have split : sumN ans (fun a => sumN (seqs ans n)
            (fun t => e memo p + costM e (k a) ((p,a)::memo) t)) =
            ans.length * (ans.length^n * e memo p) +
              sumN ans (fun a => sumN (seqs ans n) (fun t => costM e (k a) ((p,a)::memo) t)) := by
          have inner : (fun a => sumN (seqs ans n)
              (fun t => e memo p + costM e (k a) ((p,a)::memo) t)) =
              fun a => ans.length^n * e memo p +
                sumN (seqs ans n) (fun t => costM e (k a) ((p,a)::memo) t) :=
            funext (fun a => by rw [sumAdd,sumConst,seqsLen])
          rw [inner,sumAdd,sumConst]
        rw [split]
        have e3 : (ans.filter (step memo p)).length * (c * ans.length^n) =
            c * (ans.filter (step memo p)).length * ans.length^n := by
          rw [Nat.mul_left_comm,Nat.mul_assoc]
        have e4 : e memo p * ans.length * ans.length^n = ans.length * (ans.length^n * e memo p) := by
          rw [Nat.mul_comm (e memo p),Nat.mul_assoc,Nat.mul_comm (e memo p)]
        have e5 : ans.length * (c * ans.length^n) = c * ans.length^(n+1) := by
          rw [Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm (ans.length^n)]
        rw [e3] at ind
        rw [e4] at b
        rw [e5] at ind
        cases h : anyStep step memo
        · simp [h] at ind total ⊢
          omega
        · simp [h] at ind total ⊢
          omega

/-- A strategy of at most `t` asks, with `e m p ≤ α + β * |m|`, costs at
most `t * (α + β * (|memo| + t))`: the memo grows by one with each new
point. -/
theorem costMWithin [DecidableEq P] (e : List (P × A) → P → Nat) (α β : Nat)
    (h : ∀ m p, e m p ≤ α + β * m.length)
    (s : Strat P A) (t : Nat) (w : Within s t) (memo : List (P × A)) (tape : List A) :
    costM e s memo tape ≤ t * (α + β * (memo.length + t)) := by
  induction w generalizing memo tape with
  | done t => exact Nat.zero_le _
  | ask p k t _ ih =>
    cases hl : look memo p with
    | some a =>
      rw [costMSome e p k memo tape a hl]
      have i := ih a memo tape
      have m1 : t * (α + β * (memo.length + t)) ≤ (t+1) * (α + β * (memo.length + (t+1))) :=
        Nat.mul_le_mul (Nat.le_succ t) (Nat.add_le_add_left
          (Nat.mul_le_mul_left β (by omega)) α)
      exact Nat.le_trans i m1
    | none =>
      cases tape with
      | nil =>
        rw [costMNil e p k memo hl]
        exact Nat.zero_le _
      | cons a rest =>
        rw [costMCons e p k memo a rest hl]
        have i := ih a ((p,a)::memo) rest
        have hp := h memo p
        rw [List.length_cons] at i
        have same : memo.length + 1 + t = memo.length + (t+1) := by omega
        rw [same] at i
        have m2 : β * memo.length ≤ β * (memo.length + (t+1)) :=
          Nat.mul_le_mul_left β (by omega)
        rw [Nat.add_mul,Nat.one_mul]
        omega

/-- From the empty memo, for a strategy of at most `T` asks. -/
theorem memoMax [DecidableEq P] (ans : List A) (step : List (P × A) → P → A → Bool) (c α β : Nat)
    (bound : ∀ m p, c * (ans.filter (step m p)).length ≤ (α + β * m.length) * ans.length)
    (s : Strat P A) (T : Nat) (w : Within s T) (n : Nat) :
    c * ((seqs ans n).filter (fun t => anyStep step (run s [] t))).length ≤
      T * (α + β * T) * (seqs ans n).length := by
  have t := memoFrom ans step c (fun m _ => α + β * m.length) bound s [] n
  have z : anyStep step ([] : List (P × A)) = false := rfl
  rw [z] at t
  have each : ∀ tape ∈ seqs ans n,
      costM (fun (m : List (P × A)) (_ : P) => α + β * m.length) s [] tape ≤ T * (α + β * T) := by
    intro tape _
    have u := costMWithin (fun (m : List (P × A)) (_ : P) => α + β * m.length) α β
      (fun _ _ => Nat.le_refl _) s T w [] tape
    simpa using u
  have total := sumLe (seqs ans n) _ _ each
  rw [sumConst] at total
  rw [Nat.mul_comm (T * (α + β * T))]
  simp only [Bool.false_eq_true,if_false,Nat.zero_add] at t
  exact Nat.le_trans t total

/-! ## Collisions -/

section Hash
variable [DecidableEq A]

/-- Members of a list without repeats that lie in `S` are at most `|S|`. -/
theorem filterMem (ans : List A) (nd : ans.Nodup) (S : List A) :
    (ans.filter (fun a => decide (a ∈ S))).length ≤ S.length := by
  induction ans generalizing S with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    have ny : y ∉ ys := (List.nodup_cons.mp nd).1
    have ndy : ys.Nodup := (List.nodup_cons.mp nd).2
    by_cases hy : y ∈ S
    · have same : ys.filter (fun a => decide (a ∈ S)) =
          ys.filter (fun a => decide (a ∈ S.erase y)) := by
        apply List.filter_congr
        intro a ha
        have ne : a ≠ y := fun e => ny (e ▸ ha)
        simp [List.mem_erase_of_ne ne]
      have i := ih ndy (S.erase y)
      have l := List.length_erase_of_mem hy
      have pos : 0 < S.length := List.length_pos_of_mem hy
      rw [List.filter_cons]
      simp only [hy,decide_true,if_true,List.length_cons]
      rw [same]
      omega
    · rw [List.filter_cons]
      simp only [hy,decide_false,Bool.false_eq_true,if_false]
      exact ih ndy S

theorem filterImp {B : Type} (l : List B) (f g : B → Bool) (h : ∀ x ∈ l, f x = true → g x = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have i := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    rw [List.filter_cons,List.filter_cons]
    cases fx : f x
    · cases gx : g x <;> simp <;> omega
    · rw [hx fx]
      simp
      omega

/-- A new answer equals one already in the memo. -/
def collStep (m : List (P × A)) (_ : P) (a : A) : Bool := decide (a ∈ m.map Prod.snd)

/-- Two different points of the memo have the same answer. -/
def Collides (m : List (P × A)) : Prop := ∃ p q a, (p,a) ∈ m ∧ (q,a) ∈ m ∧ p ≠ q

theorem collOfCollides (m : List (P × A)) (h : Collides m) : anyStep collStep m = true := by
  induction m with
  | nil =>
    obtain ⟨p,q,a,hp,_,_⟩ := h
    cases hp
  | cons x m ih =>
    obtain ⟨p0,a0⟩ := x
    obtain ⟨p,q,a,hp,hq,ne⟩ := h
    show (collStep m p0 a0 || anyStep collStep m) = true
    cases List.mem_cons.mp hp with
    | inl ep =>
      cases List.mem_cons.mp hq with
      | inl eq =>
        exact absurd ((Prod.mk.inj ep).1.trans (Prod.mk.inj eq).1.symm) ne
      | inr mq =>
        have : collStep m p0 a0 = true := by
          simp only [collStep,decide_eq_true_eq,List.mem_map]
          exact ⟨(q,a),mq,(Prod.mk.inj ep).2⟩
        simp [this]
    | inr mp =>
      cases List.mem_cons.mp hq with
      | inl eq =>
        have : collStep m p0 a0 = true := by
          simp only [collStep,decide_eq_true_eq,List.mem_map]
          exact ⟨(p,a),mp,(Prod.mk.inj eq).2⟩
        simp [this]
      | inr mq =>
        have := ih ⟨p,q,a,mp,mq,ne⟩
        simp [this]

/-- The collision bound. Answers are uniform on a list `ans` without
repeats, of size `H`. For a strategy of at most `T` asks, the tapes on
which two different asked points got the same answer are at most
`T * T / H` of all tapes. -/
theorem collisionBound [DecidableEq P] (ans : List A) (nd : ans.Nodup)
    (s : Strat P A) (T : Nat) (w : Within s T) (n : Nat) :
    ans.length * ((seqs ans n).filter (fun t =>
      @decide (Collides (run s [] t)) (Classical.propDecidable _))).length ≤
      T * T * (seqs ans n).length := by
  have b := memoMax ans (collStep (P:=P)) ans.length 0 1
    (fun m p => by
      have f := filterMem ans nd (m.map Prod.snd)
      rw [List.length_map] at f
      have e : (fun a => collStep m p a) = fun a => decide (a ∈ m.map Prod.snd) := rfl
      rw [show collStep m p = fun a => decide (a ∈ m.map Prod.snd) from e]
      rw [Nat.zero_add,Nat.one_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ f) s T w n
  rw [Nat.zero_add,Nat.one_mul] at b
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) b
  apply filterImp
  intro t _ h
  exact collOfCollides _ (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-- The preimage bound. A target answer fixed in the point: the tapes on
which some asked point `p` got the answer `target p` are at most `T / H`. -/
theorem preimageBound [DecidableEq P] (ans : List A) (nd : ans.Nodup) (target : P → A)
    (s : Strat P A) (T : Nat) (w : Within s T) (n : Nat) :
    ans.length * ((seqs ans n).filter
      (fun t => hasBad (fun p a => decide (a = target p)) (run s [] t))).length ≤
      T * 1 * (seqs ans n).length := by
  apply oracleMax ans (fun p a => decide (a = target p)) ans.length 1
  · intro p
    have f := filterMem ans nd [target p]
    have e : (fun a => decide (a ∈ [target p])) = fun a => decide (a = target p) := by
      funext a
      simp
    rw [e] at f
    rw [Nat.one_mul,Nat.mul_comm]
    have g := Nat.mul_le_mul_right ans.length f
    simpa using g
  · exact w
end Hash

/-! ## Clean memos

`mentions p` lists the answers that are written inside the point `p`: the
two children of a tree node, the state a transcript step starts from, a
root that a transcript absorbs. A memo is clean if no answer, when it was
drawn, was equal to an earlier answer, or to an answer mentioned by an
earlier point or by its own point. -/

section Clean
variable [DecidableEq A] (mentions : P → List A)

/-- The answers a new answer must avoid: those its point mentions, and
for each entry of the memo its answer and those its point mentions. -/
def targets (m : List (P × A)) (p : P) : List A :=
  mentions p ++ m.flatMap (fun qb => qb.2 :: mentions qb.1)

def cleanStep (m : List (P × A)) (p : P) (a : A) : Bool := decide (a ∈ targets mentions m p)

/-- No entry of the memo was a collision or a hit when it was added. -/
def Clean (m : List (P × A)) : Prop := anyStep (cleanStep mentions) m = false

omit [DecidableEq A] in
theorem targetsLen (μ : Nat) (cap : ∀ p, (mentions p).length ≤ μ) (m : List (P × A)) (p : P) :
    (targets mentions m p).length ≤ μ + (μ+1) * m.length := by
  have fl : (m.flatMap (fun qb => qb.2 :: mentions qb.1)).length ≤ (μ+1) * m.length := by
    induction m with
    | nil => simp
    | cons x m ih =>
      have c := cap x.1
      rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,Nat.mul_add,
        Nat.mul_one]
      omega
  have c := cap p
  rw [targets,List.length_append]
  omega

/-- The bound for clean memos. Answers uniform on `ans`, without repeats;
each point mentions at most `μ` answers. For a strategy of at most `T`
asks, the tapes whose memo is not clean are at most
`T * (μ + (μ+1) * T) / |ans|` of all tapes. -/
theorem cleanBound [DecidableEq P] (ans : List A) (nd : ans.Nodup)
    (μ : Nat) (cap : ∀ p, (mentions p).length ≤ μ)
    (s : Strat P A) (T : Nat) (w : Within s T) (n : Nat) :
    ans.length * ((seqs ans n).filter
      (fun t => anyStep (cleanStep mentions) (run s [] t))).length ≤
      T * (μ + (μ+1) * T) * (seqs ans n).length := by
  apply memoMax ans (cleanStep mentions) ans.length μ (μ+1) _ s T w n
  intro m p
  have f := filterMem ans nd (targets mentions m p)
  have l := targetsLen mentions μ cap m p
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_trans f l)

theorem cleanTail (x : P × A) (m : List (P × A)) (h : Clean mentions (x::m)) :
    Clean mentions m := by
  obtain ⟨p,a⟩ := x
  have e : (cleanStep mentions m p a || anyStep (cleanStep mentions) m) = false := h
  exact (Bool.or_eq_false_iff.mp e).2

theorem cleanHead (p : P) (a : A) (m : List (P × A)) (h : Clean mentions ((p,a)::m)) :
    a ∉ targets mentions m p := by
  have e : (cleanStep mentions m p a || anyStep (cleanStep mentions) m) = false := h
  have f := (Bool.or_eq_false_iff.mp e).1
  exact of_decide_eq_false f

/-- A clean memo is clean from any entry on, and that entry's answer
avoided its targets. -/
theorem cleanSplit (pre : List (P × A)) (p : P) (a : A) (post : List (P × A))
    (h : Clean mentions (pre ++ (p,a)::post)) :
    a ∉ targets mentions post p ∧ Clean mentions post := by
  induction pre with
  | nil => exact ⟨cleanHead mentions p a post h,cleanTail mentions _ _ h⟩
  | cons x pre ih => exact ih (cleanTail mentions x _ h)

theorem cleanSuffix (ext m0 : List (P × A)) (h : Clean mentions (ext ++ m0)) :
    Clean mentions m0 := by
  induction ext with
  | nil => exact h
  | cons x ext ih => exact ih (cleanTail mentions x _ h)

omit [DecidableEq A] in
theorem targetAns (m : List (P × A)) (p q : P) (b : A) (h : (q,b) ∈ m) :
    b ∈ targets mentions m p := by
  rw [targets,List.mem_append,List.mem_flatMap]
  exact .inr ⟨(q,b),h,by simp⟩

omit [DecidableEq A] in
theorem targetMention (m : List (P × A)) (p q : P) (a b : A) (h : (q,a) ∈ m)
    (hb : b ∈ mentions q) : b ∈ targets mentions m p := by
  rw [targets,List.mem_append,List.mem_flatMap]
  exact .inr ⟨(q,a),h,by simp [hb]⟩

omit [DecidableEq A] in
theorem targetSelf (m : List (P × A)) (p : P) (b : A) (hb : b ∈ mentions p) :
    b ∈ targets mentions m p := by
  rw [targets,List.mem_append]
  exact .inl hb

/-- A clean memo has no collision: an answer has one point. -/
theorem cleanInj (m : List (P × A)) (h : Clean mentions m) (p q : P) (a : A)
    (hp : (p,a) ∈ m) (hq : (q,a) ∈ m) : p = q := by
  induction m with
  | nil => cases hp
  | cons x m ih =>
    obtain ⟨p0,a0⟩ := x
    have nh := cleanHead mentions p0 a0 m h
    have ct := cleanTail mentions _ _ h
    cases List.mem_cons.mp hp with
    | inl ep =>
      cases List.mem_cons.mp hq with
      | inl eq => exact (Prod.mk.inj ep).1.trans (Prod.mk.inj eq).1.symm
      | inr mq =>
        exact absurd (targetAns mentions m p0 q a0 ((Prod.mk.inj ep).2 ▸ mq)) nh
    | inr mp =>
      cases List.mem_cons.mp hq with
      | inl eq =>
        exact absurd (targetAns mentions m p0 p a0 ((Prod.mk.inj eq).2 ▸ mp)) nh
      | inr mq => exact ih ct mp mq

/-- In a clean memo, a point's own answer is not among those it mentions. -/
theorem cleanNoSelf (m : List (P × A)) (h : Clean mentions m) (p : P) (a : A)
    (hp : (p,a) ∈ m) : a ∉ mentions p := by
  obtain ⟨pre,post,e⟩ := List.append_of_mem hp
  rw [e] at h
  intro ha
  exact (cleanSplit mentions pre p a post h).1 (targetSelf mentions post p a ha)

/-- Answers come before the points that mention them. The memo is
`ext ++ m0`, the entries of `m0` being the older ones. If a point of `m0`
mentions `b`, an entry of the whole memo with answer `b` is in `m0`. -/
theorem cleanOlder (ext m0 : List (P × A)) (h : Clean mentions (ext ++ m0))
    (p q : P) (a b : A) (hp : (p,a) ∈ m0) (hb : b ∈ mentions p)
    (hq : (q,b) ∈ ext ++ m0) : (q,b) ∈ m0 := by
  cases List.mem_append.mp hq with
  | inr h0 => exact h0
  | inl he =>
    obtain ⟨e1,e2,e⟩ := List.append_of_mem he
    rw [e,List.append_assoc,List.cons_append] at h
    have no := (cleanSplit mentions e1 q b (e2 ++ m0) h).1
    exact absurd (targetMention mentions (e2 ++ m0) q p a b
      (List.mem_append.mpr (.inr hp)) hb) no
end Clean

/-! ## Merkle trees over the oracle -/

section Tree
variable [DecidableEq A] {R : Type} (mentions : P → List A)
variable (leafP : R → P) (nodeP : A → A → P)

/-- A path from a node value down to a leaf, in a memo. Each step names
whether the path goes to the right child (`true`) and the value of the
other child. `Down m path v r`: starting at the value `v`, the memo has the
node entries of the path and ends at an entry of the leaf `r`. -/
def Down (m : List (P × A)) : List (Bool × A) → A → R → Prop
  | [], v, r => (leafP r, v) ∈ m
  | (b,s)::rest, v, r =>
      ∃ c, (nodeP (if b then s else c) (if b then c else s), v) ∈ m ∧ Down m rest c r

omit [DecidableEq A] in
theorem downMono (m m' : List (P × A)) (sub : ∀ x ∈ m, x ∈ m')
    (path : List (Bool × A)) (v : A) (r : R) (h : Down leafP nodeP m path v r) :
    Down leafP nodeP m' path v r := by
  induction path generalizing v with
  | nil => exact sub _ h
  | cons x rest ih =>
    obtain ⟨b,s⟩ := x
    obtain ⟨c,hc,hr⟩ := h
    exact ⟨c,sub _ hc,ih c hr⟩

/-- Extraction, the step that matters. The memo is `ext ++ m0`, clean. If
a point of the older part `m0` mentions the value `v`, every path below
`v` in the whole memo is a path of `m0`: no entry of it was added later. -/
theorem downOld (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0))
    (path : List (Bool × A)) (v : A) (r : R)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ v ∈ mentions p)
    (h : Down leafP nodeP (ext ++ m0) path v r) : Down leafP nodeP m0 path v r := by
  induction path generalizing v with
  | nil =>
    obtain ⟨p,a,hp,hv⟩ := rooted
    exact cleanOlder mentions ext m0 clean p (leafP r) a v hp hv h
  | cons x rest ih =>
    obtain ⟨b,s⟩ := x
    obtain ⟨p,a,hp,hv⟩ := rooted
    obtain ⟨c,hc,hr⟩ := h
    have old := cleanOlder mentions ext m0 clean p _ a v hp hv hc
    refine ⟨c,old,ih c ⟨_,v,old,?_⟩ hr⟩
    cases b
    · exact (nodeMentions c s).1
    · exact (nodeMentions s c).2

/-- In a clean memo a value and the turns of a path fix the leaf and the
whole path: two paths from the same value with the same turns are the
same path to the same leaf. -/
theorem downUnique (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (m : List (P × A)) (clean : Clean mentions m)
    (path path' : List (Bool × A)) (v : A) (r r' : R)
    (turns : path.map Prod.fst = path'.map Prod.fst)
    (h : Down leafP nodeP m path v r) (h' : Down leafP nodeP m path' v r') :
    r = r' ∧ path = path' := by
  induction path generalizing path' v with
  | nil =>
    cases path' with
    | nil => exact ⟨leafInj r r' (cleanInj mentions m clean _ _ v h h'),rfl⟩
    | cons y rest' => simp at turns
  | cons x rest ih =>
    cases path' with
    | nil => simp at turns
    | cons y rest' =>
      obtain ⟨b,s⟩ := x
      obtain ⟨b',s'⟩ := y
      simp only [List.map_cons,List.cons.injEq] at turns
      obtain ⟨eb,et⟩ := turns
      subst eb
      obtain ⟨c,hc,hr⟩ := h
      obtain ⟨c',hc',hr'⟩ := h'
      have same := cleanInj mentions m clean _ _ v hc hc'
      have parts := nodeInj _ _ _ _ same
      have ec : c = c' := by
        cases b
        · exact parts.1
        · exact parts.2
      have es : s = s' := by
        cases b
        · exact parts.2
        · exact parts.1
      subst ec
      subst es
      obtain ⟨er,ep⟩ := ih rest' c et hr hr'
      exact ⟨er,by rw [ep]⟩

/-- The leaf at the place `idx` of the tree under the value `rt`, as a
memo has it: some path with those turns leads from `rt` to the leaf. -/
def Ext (m : List (P × A)) (rt : A) (idx : List Bool) (r : R) : Prop :=
  ∃ path, path.map Prod.fst = idx ∧ Down leafP nodeP m path rt r

/-- A clean memo has at most one leaf at each place of a tree. -/
theorem extUnique (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (m : List (P × A)) (clean : Clean mentions m) (rt : A) (idx : List Bool) (r r' : R)
    (h : Ext leafP nodeP m rt idx r) (h' : Ext leafP nodeP m rt idx r') : r = r' := by
  obtain ⟨path,e,d⟩ := h
  obtain ⟨path',e',d'⟩ := h'
  exact (downUnique mentions leafP nodeP leafInj nodeInj m clean path path' rt r r'
    (e.trans e'.symm) d d').1

omit [DecidableEq A] in
theorem lookMem [DecidableEq P] (m : List (P × A)) (p : P) (a : A) (h : look m p = some a) :
    (p,a) ∈ m := by
  induction m with
  | nil => cases h
  | cons x m ih =>
    obtain ⟨q,b⟩ := x
    by_cases e : q = p
    · have : look ((q,b)::m) p = some b := by simp [look,e]
      rw [this] at h
      cases h
      rw [e]
      simp
    · have : look ((q,b)::m) p = look m p := by simp [look,e]
      rw [this] at h
      exact List.mem_cons.mpr (.inr (ih h))

/-- The verifier's walk: from a leaf's value up the tree, a step for each
(turn, sibling), reading the node's value in the memo. -/
def up [DecidableEq P] (m : List (P × A)) : List (Bool × A) → A → Option A
  | [], v => some v
  | (b,s)::rest, v =>
      match look m (nodeP (if b then s else v) (if b then v else s)) with
      | none => none
      | some w => up m rest w

/-- The verifier accepts the leaf `r` with the path `path`, listed from
the leaf up, against the root `rt`. Its own asks are in the memo. -/
def Accepts [DecidableEq P] (m : List (P × A)) (rt : A) (r : R) (path : List (Bool × A)) : Prop :=
  ∃ v0, look m (leafP r) = some v0 ∧ up nodeP m path v0 = some rt

omit [DecidableEq A] in
theorem upDown [DecidableEq P] (m : List (P × A)) (path t : List (Bool × A)) (v rt : A) (r : R)
    (h : up nodeP m path v = some rt) (below : Down leafP nodeP m t v r) :
    Down leafP nodeP m (path.reverse ++ t) rt r := by
  induction path generalizing v t with
  | nil =>
    simp only [up,Option.some.injEq] at h
    subst h
    simpa using below
  | cons x rest ih =>
    obtain ⟨b,s⟩ := x
    cases hl : look m (nodeP (if b then s else v) (if b then v else s)) with
    | none => simp [up,hl] at h
    | some w =>
      have hw : up nodeP m rest w = some rt := by simpa [up,hl] using h
      have step : Down leafP nodeP m ((b,s)::t) w r := ⟨v,lookMem m _ w hl,below⟩
      have := ih ((b,s)::t) w hw step
      simpa [List.reverse_cons,List.append_assoc] using this

omit [DecidableEq A] in
theorem acceptsDown [DecidableEq P] (m : List (P × A)) (rt : A) (r : R)
    (path : List (Bool × A)) (h : Accepts leafP nodeP m rt r path) :
    Down leafP nodeP m path.reverse rt r := by
  obtain ⟨v0,hl,hu⟩ := h
  have := upDown leafP nodeP m path [] v0 rt r hu (lookMem m _ v0 hl)
  simpa using this

/-- Extraction. The memo at the end is `ext ++ m0`, clean, and a point of
`m0` mentions the root (the root was absorbed, or sent, by then). Then
every opening the verifier accepts at the end is of a leaf that `m0`
already has at that place of the tree, and `m0` has one leaf there. -/
theorem extraction [DecidableEq P]
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p)
    (r : R) (path : List (Bool × A)) (h : Accepts leafP nodeP (ext ++ m0) rt r path) :
    Ext leafP nodeP m0 rt (path.reverse.map Prod.fst) r :=
  ⟨path.reverse,rfl,downOld mentions leafP nodeP nodeMentions ext m0 clean path.reverse rt r
    rooted (acceptsDown leafP nodeP (ext ++ m0) rt r path h)⟩
end Tree

/-- A run only adds entries in front of the memo it starts from. So the
memo at any earlier moment of a run is a tail of the memo at the end. -/
theorem runExt [DecidableEq P] (s : Strat P A) (memo : List (P × A)) (tape : List A) :
    ∃ ext, run s memo tape = ext ++ memo := by
  induction s generalizing memo tape with
  | done => exact ⟨[],rfl⟩
  | ask p k ih =>
    cases hl : look memo p with
    | some a =>
      rw [runSome p k memo tape a hl]
      exact ih a memo tape
    | none =>
      cases tape with
      | nil =>
        rw [runNil p k memo hl]
        exact ⟨[],rfl⟩
      | cons a rest =>
        rw [runCons p k memo a rest hl]
        obtain ⟨ext,e⟩ := ih a ((p,a)::memo) rest
        exact ⟨ext ++ [(p,a)],by rw [e]; simp⟩

/-! ## Hash chains: a transcript digest determines what was absorbed -/

section Chain
variable [DecidableEq A] {I : Type} (mentions : P → List A) (absorbP : A → I → P)

/-- How old the entry with answer `a` is: the number of entries from it to
the oldest, or zero if no entry has that answer. -/
def ageOf : List (P × A) → A → Nat
  | [], _ => 0
  | (_,b)::rest, a => if b = a then rest.length + 1 else ageOf rest a

theorem ageLe (m : List (P × A)) (a : A) : ageOf m a ≤ m.length := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons x m ih =>
    obtain ⟨q,b⟩ := x
    by_cases e : b = a
    · simp [ageOf,e]
    · simp only [ageOf,e,if_false,List.length_cons]
      omega

/-- In a clean memo, an answer that a point mentions is older than the
point's own answer. -/
theorem ageLt (m : List (P × A)) (clean : Clean mentions m) (p q : P) (a b : A)
    (hp : (p,a) ∈ m) (hb : b ∈ mentions p) (hq : (q,b) ∈ m) : ageOf m b < ageOf m a := by
  induction m with
  | nil => cases hp
  | cons x m ih =>
    obtain ⟨p0,a0⟩ := x
    have nh := cleanHead mentions p0 a0 m clean
    have ct := cleanTail mentions _ _ clean
    cases List.mem_cons.mp hp with
    | inl ep =>
      obtain ⟨e1,e2⟩ := Prod.mk.inj ep
      subst e1
      subst e2
      have ne : ¬ a = b := fun e => nh (targetSelf mentions m p a (e ▸ hb))
      have l := ageLe m b
      simp only [ageOf,ne,if_false,if_true]
      omega
    | inr mp =>
      have na : ¬ a0 = a := fun e => nh (e ▸ targetAns mentions m p0 p a mp)
      have nb : ¬ a0 = b := fun e => nh (e ▸ targetMention mentions m p0 p a b mp hb)
      cases List.mem_cons.mp hq with
      | inl eq => exact absurd (Prod.mk.inj eq).2.symm nb
      | inr mq =>
        simp only [ageOf,na,nb,if_false]
        exact ih ct mp mq

/-- A chain of absorptions in a memo. `Reach m d0 items d`: starting from
the state `d0`, absorbing `items` (the last absorbed first in the list)
gives the state `d`, each step being an entry of the memo. -/
def Reach (m : List (P × A)) (d0 : A) : List I → A → Prop
  | [], d => d = d0
  | i::prev, d => ∃ d', (absorbP d' i, d) ∈ m ∧ Reach m d0 prev d'

omit [DecidableEq A] in
theorem reachAns (m : List (P × A)) (d0 : A) (start : ∃ q, (q,d0) ∈ m)
    (items : List I) (d : A) (h : Reach absorbP m d0 items d) : ∃ q, (q,d) ∈ m := by
  cases items with
  | nil => exact h ▸ start
  | cons i prev =>
    obtain ⟨d',hd,_⟩ := h
    exact ⟨_,hd⟩

/-- States along a chain get younger: the start is no younger than any
state reached from it. -/
theorem reachAge (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (m : List (P × A)) (clean : Clean mentions m) (d0 : A) (start : ∃ q, (q,d0) ∈ m)
    (items : List I) (d : A) (h : Reach absorbP m d0 items d) : ageOf m d0 ≤ ageOf m d := by
  induction items generalizing d with
  | nil => exact h ▸ Nat.le_refl _
  | cons i prev ih =>
    obtain ⟨d',hd,hr⟩ := h
    have i1 := ih d' hr
    obtain ⟨q,hq⟩ := reachAns absorbP m d0 start prev d' hr
    have i2 := ageLt mentions m clean _ q d d' hd (absorbMentions d' i) hq
    omega

/-- No chain returns to its start. -/
theorem noCycle (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (m : List (P × A)) (clean : Clean mentions m) (d0 d' : A) (i : I) (prev : List I)
    (last : (absorbP d' i, d0) ∈ m) (h : Reach absorbP m d0 prev d') : False := by
  have start : ∃ q, (q,d0) ∈ m := ⟨_,last⟩
  have i1 := reachAge mentions absorbP absorbMentions m clean d0 start prev d' h
  obtain ⟨q,hq⟩ := reachAns absorbP m d0 start prev d' h
  have i2 := ageLt mentions m clean _ q d0 d' last (absorbMentions d' i) hq
  omega

/-- In a clean memo a state determines what was absorbed to reach it:
two lists of items that lead from the same start to the same state are
the same list. So a point that carries a transcript state carries, in
effect, the whole transcript. -/
theorem reachUnique (absorbInj : ∀ d i d' i', absorbP d i = absorbP d' i' → d = d' ∧ i = i')
    (absorbMentions : ∀ d i, d ∈ mentions (absorbP d i))
    (m : List (P × A)) (clean : Clean mentions m) (d0 : A)
    (xs ys : List I) (d : A)
    (hx : Reach absorbP m d0 xs d) (hy : Reach absorbP m d0 ys d) : xs = ys := by
  induction xs generalizing ys d with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j q =>
      obtain ⟨d',hd,hr⟩ := hy
      have e : d = d0 := hx
      subst e
      exact (noCycle mentions absorbP absorbMentions m clean d d' j q hd hr).elim
  | cons i p ih =>
    cases ys with
    | nil =>
      obtain ⟨d',hd,hr⟩ := hx
      have e : d = d0 := hy
      subst e
      exact (noCycle mentions absorbP absorbMentions m clean d d' i p hd hr).elim
    | cons j q =>
      obtain ⟨d1,h1,r1⟩ := hx
      obtain ⟨d2,h2,r2⟩ := hy
      have same := cleanInj mentions m clean _ _ d h1 h2
      obtain ⟨ed,ei⟩ := absorbInj _ _ _ _ same
      subst ed
      subst ei
      rw [ih q d1 r1 r2]
end Chain

/-! ## The tapes on which extraction holds -/

section Good
variable [DecidableEq A] {R : Type} (mentions : P → List A)
variable (leafP : R → P) (nodeP : A → A → P)

/-- What a memo at the end of a run must give: for every way of cutting it
into a later part and an older part `m0` in which some point mentions a
root, each opening accepted against that root is of a leaf `m0` has at
that place, and `m0` has one leaf at each place. -/
def Extractable [DecidableEq P] (m : List (P × A)) : Prop :=
  ∀ (ext m0 : List (P × A)) (rt : A), m = ext ++ m0 → (∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p) →
    (∀ r path, Accepts leafP nodeP m rt r path →
      Ext leafP nodeP m0 rt (path.reverse.map Prod.fst) r) ∧
    (∀ idx r r', Ext leafP nodeP m0 rt idx r → Ext leafP nodeP m0 rt idx r' → r = r')

theorem extractableOfClean [DecidableEq P]
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (m : List (P × A)) (clean : Clean mentions m) : Extractable mentions leafP nodeP m := by
  intro ext m0 rt e rooted
  subst e
  exact ⟨fun r path h => extraction mentions leafP nodeP nodeMentions ext m0 clean rt rooted r
      path h,
    fun idx r r' h h' => extUnique mentions leafP nodeP leafInj nodeInj m0
      (cleanSuffix mentions ext m0 clean) rt idx r r' h h'⟩

/-- The extraction theorem with its count. Answers are uniform on `ans`,
of size `H`, without repeats, and a point mentions at most `μ` answers.
For a strategy of at most `T` asks, the tapes at whose end extraction
fails for some root and some cut are at most `T * (μ + (μ+1) * T) / H`
of all tapes. For a tree alone `μ = 2`. -/
theorem extractionBound [DecidableEq P]
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ans : List A) (nd : ans.Nodup) (μ : Nat) (cap : ∀ p, (mentions p).length ≤ μ)
    (s : Strat P A) (T : Nat) (w : Within s T) (n : Nat) :
    ans.length * ((seqs ans n).filter (fun t =>
      @decide (¬ Extractable mentions leafP nodeP (run s [] t)) (Classical.propDecidable _))).length ≤
      T * (μ + (μ+1) * T) * (seqs ans n).length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (cleanBound mentions ans nd μ cap s T w n)
  apply filterImp
  intro t _ h
  have no := @of_decide_eq_true _ (Classical.propDecidable _) h
  cases c : anyStep (cleanStep mentions) (run s [] t) with
  | true => rfl
  | false =>
    exact absurd (extractableOfClean mentions leafP nodeP leafInj nodeInj nodeMentions _ c) no
end Good

#print axioms memoFrom
#print axioms memoMax
#print axioms collisionBound
#print axioms preimageBound
#print axioms cleanBound
#print axioms cleanOlder
#print axioms downOld
#print axioms downUnique
#print axioms extUnique
#print axioms extraction
#print axioms extractionBound
#print axioms runExt
#print axioms reachUnique
end MerkleOracle
