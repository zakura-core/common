/-
OracleSides • Lean 4.24.0 • Std only
Run LEAN_PATH=<dir of OracleRounds.olean> lean -DwarningAsError=true OracleSides.lean

Two oracles for a work-gated attempt.

`OracleRounds` bounds an adversary against one lazily sampled oracle, and
treats a work-gated message as one point whose answer is the pair (work
word, challenge). In the code they are two hashes. Here they are two
oracle points.

The model
* An attempt is a point `p : P`. Its two sides are the oracle points
  `(p,false)`, the work word, and `(p,true)`, the challenge. A strategy is
  an ordinary `OracleRounds.Strat (P × Bool) A`: it asks either side of
  any attempt, in any order, at any time, or one side only, and goes on
  with the whole answer of the side it asked.
* Each side is answered once, by the next answer of the tape, when it is
  first asked: the two sides of an attempt are two independent lazily
  sampled answers. Nothing is drawn for a side that is not asked.
* `gated p` says whether `p` has a work check. An attempt of a gated point
  is in error when the answer of its work side passes (`passA p`) and the
  answer of its challenge side is an error (`badA p`). A point that is not
  gated is in error when the answer of its challenge side is.

Proved
* `sidesCost`   the tapes on which the memo ends with an attempt in error
                are at most the sum over the tapes of `e p` over the sides
                first asked, where for a gated point `e p / c` bounds the
                PRODUCT of the two fractions, and for another point the
                fraction of its errors. Both sides of an attempt are
                charged, so an attempt asked on both sides counts twice.
* `sidesMax`    at most `T` asks of sides: `T * E / c` of the tapes.
* `mixCost`, `mixMax`
                the same from a bound on the errors of the one-oracle
                model. `mix p b a` is the answer `a` with the work word of
                `b` in its place. If the one-oracle error factors through
                it (`bad p (mix p b a) = passA p b && badO p a`) and `mix`
                is uniform on the answers, then the memo assembled from
                the two sides (`asm`) has an error on at most the same
                part of the tapes as the one-oracle theorem gives, with
                `T` counting asks of sides.

Why the product is the right charge. A strategy may look at the
challenges of many attempts and ask for the work word of a lucky one
only. When it asks the second side the first is known, so the second
side alone decides, with its own fraction, which is not small. The proof
does not charge the second ask. It keeps, for each attempt whose first
side came out in the adversary's favour, the fraction of the other side
as a debt (`phi`), paid for in expectation by the product charged when
the first side was asked.
-/
import OracleRounds

namespace OracleSides
open OracleRounds
variable {P A : Type}

def bit (b : Bool) : Nat := if b then 1 else 0

theorem filterBit (l : List A) (f : A → Bool) : (l.filter f).length = sumN l (fun a => bit (f a)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [sumCons,List.filter_cons]
    cases h : f x <;> simp [bit,ih] <;> omega

theorem lookHead [DecidableEq P] (q : P) (a : A) (M : List (P × A)) :
    look ((q,a)::M) q = some a := by simp [look]

theorem lookTail [DecidableEq P] (q r : P) (a : A) (M : List (P × A)) (h : q ≠ r) :
    look ((q,a)::M) r = look M r := by simp [look,h]

theorem lookMem [DecidableEq P] (M : List (P × A)) (q : P) (a : A) (h : look M q = some a) :
    (q,a) ∈ M := by
  induction M with
  | nil => cases h
  | cons x M ih =>
    obtain ⟨r,b⟩ := x
    by_cases e : r = q
    · subst e
      rw [lookHead] at h
      cases h
      simp
    · rw [lookTail r q b M e] at h
      exact List.mem_cons_of_mem _ (ih h)

section Sides
variable [DecidableEq P]
variable (ans : List A) (gated : P → Bool) (passA badA : P → A → Bool) (C : Nat)

/-- The attempt at `p` is in error in the memo. -/
def errP (M : List ((P × Bool) × A)) (p : P) : Bool :=
  if gated p then
    match look M (p,false), look M (p,true) with
    | some b, some a => passA p b && badA p a
    | _, _ => false
  else
    match look M (p,true) with
    | some a => badA p a
    | none => false

/-- Some attempt of the memo is in error. -/
def errL (M : List ((P × Bool) × A)) : Bool := M.any (fun e => errP gated passA badA M e.1.1)

/-- What the attempt at `p` owes: everything once it is in error, the
fraction of the missing side when the side that is there came out in the
adversary's favour, and nothing otherwise. In units of `C * |ans|`. -/
def phi (M : List ((P × Bool) × A)) (p : P) : Nat :=
  if gated p then
    match look M (p,false), look M (p,true) with
    | some b, some a => if passA p b && badA p a then C * ans.length else 0
    | some b, none => if passA p b then C * (ans.filter (badA p)).length else 0
    | none, some a => if badA p a then C * (ans.filter (passA p)).length else 0
    | none, none => 0
  else
    match look M (p,true) with
    | some a => if badA p a then C * ans.length else 0
    | none => 0

theorem phiErr (M : List ((P × Bool) × A)) (p : P) (h : errP gated passA badA M p = true) :
    phi ans gated passA badA C M p = C * ans.length := by
  unfold errP at h
  unfold phi
  cases hg : gated p
  · simp only [hg,Bool.false_eq_true,if_false] at h ⊢
    cases hc : look M (p,true) with
    | none => simp [hc] at h
    | some a => simp only [hc] at h ⊢; simp [h]
  · simp only [hg,if_true] at h ⊢
    cases hw : look M (p,false) with
    | none => simp [hw] at h
    | some b =>
      cases hc : look M (p,true) with
      | none => simp [hw,hc] at h
      | some a => simp only [hw,hc] at h ⊢; simp [h]

theorem phiNil (p : P) : phi ans gated passA badA C [] p = 0 := by
  unfold phi
  cases gated p <;> simp [look]

/-- Another attempt owes what it owed. -/
theorem phiOther (M : List ((P × Bool) × A)) (q : P × Bool) (a : A) (p : P) (h : p ≠ q.1) :
    phi ans gated passA badA C ((q,a)::M) p = phi ans gated passA badA C M p := by
  have n1 : q ≠ (p,false) := fun e => h (by rw [e])
  have n2 : q ≠ (p,true) := fun e => h (by rw [e])
  unfold phi
  rw [lookTail q _ a M n1,lookTail q _ a M n2]

/-- One fresh side. Summed over its answer, what the attempt owes
afterwards is what it owed before, once for each answer, plus the charge
of the side. -/
theorem phiStep (e : P → Nat)
    (hg : ∀ p, gated p = true → C * ((ans.filter (passA p)).length *
      (ans.filter (badA p)).length) ≤ e p * (ans.length * ans.length))
    (hs : ∀ p, gated p = false → C * (ans.filter (badA p)).length ≤ e p * ans.length)
    (M : List ((P × Bool) × A)) (q : P × Bool) (fresh : look M q = none) :
    sumN ans (fun a => phi ans gated passA badA C ((q,a)::M) q.1) ≤
      ans.length * phi ans gated passA badA C M q.1 + e q.1 * (ans.length * ans.length) := by
  obtain ⟨p,σ⟩ := q
  cases σ
  · -- the work side
    have other : ∀ a, look (((p,false),a)::M) (p,true) = look M (p,true) :=
      fun a => lookTail _ _ a M (by simp)
    have here : ∀ a, look (((p,false),a)::M) (p,false) = some a := fun a => lookHead _ a M
    cases hgp : gated p
    · have same : ∀ a, phi ans gated passA badA C (((p,false),a)::M) p =
          phi ans gated passA badA C M p := by
        intro a
        unfold phi
        simp only [hgp,Bool.false_eq_true,if_false,other]
      simp only [same]
      rw [sumConst]
      exact Nat.le_add_right _ _
    · cases hc : look M (p,true) with
      | none =>
        have now : ∀ a, phi ans gated passA badA C (((p,false),a)::M) p =
            bit (passA p a) * (C * (ans.filter (badA p)).length) := by
          intro a
          unfold phi
          simp only [hgp,if_true,other,here,hc]
          cases passA p a <;> simp [bit]
        simp only [now]
        have sc : sumN ans (fun a => bit (passA p a) * (C * (ans.filter (badA p)).length)) =
            (C * (ans.filter (badA p)).length) * sumN ans (fun a => bit (passA p a)) := by
          rw [← sumScale]
          congr 1
          funext a
          exact Nat.mul_comm _ _
        rw [sc,← filterBit]
        have t := hg p hgp
        have e1 : C * (ans.filter (badA p)).length * (ans.filter (passA p)).length =
            C * ((ans.filter (passA p)).length * (ans.filter (badA p)).length) := by
          rw [Nat.mul_assoc,Nat.mul_comm (ans.filter (badA p)).length]
        rw [e1]
        exact Nat.le_trans t (Nat.le_add_left _ _)
      | some c =>
        have now : ∀ a, phi ans gated passA badA C (((p,false),a)::M) p =
            bit (passA p a) * (if badA p c then C * ans.length else 0) := by
          intro a
          unfold phi
          simp only [hgp,if_true,other,here,hc]
          cases passA p a <;> cases badA p c <;> simp [bit]
        have was : phi ans gated passA badA C M p =
            if badA p c then C * (ans.filter (passA p)).length else 0 := by
          unfold phi
          simp only [hgp,if_true,fresh,hc]
        simp only [now]
        have sc : sumN ans (fun a => bit (passA p a) * (if badA p c then C * ans.length else 0)) =
            (if badA p c then C * ans.length else 0) * sumN ans (fun a => bit (passA p a)) := by
          rw [← sumScale]
          congr 1
          funext a
          exact Nat.mul_comm _ _
        rw [sc,← filterBit,was]
        cases badA p c
        · simp
        · simp only [if_true]
          have e1 : C * ans.length * (ans.filter (passA p)).length =
              ans.length * (C * (ans.filter (passA p)).length) := by
            rw [Nat.mul_comm C,Nat.mul_assoc]
          rw [e1]
          exact Nat.le_add_right _ _
  · -- the challenge side
    have other : ∀ a, look (((p,true),a)::M) (p,false) = look M (p,false) :=
      fun a => lookTail _ _ a M (by simp)
    have here : ∀ a, look (((p,true),a)::M) (p,true) = some a := fun a => lookHead _ a M
    cases hgp : gated p
    · have now : ∀ a, phi ans gated passA badA C (((p,true),a)::M) p =
          bit (badA p a) * (C * ans.length) := by
        intro a
        unfold phi
        simp only [hgp,Bool.false_eq_true,if_false,here]
        cases badA p a <;> simp [bit]
      simp only [now]
      have sc : sumN ans (fun a => bit (badA p a) * (C * ans.length)) =
          (C * ans.length) * sumN ans (fun a => bit (badA p a)) := by
        rw [← sumScale]
        congr 1
        funext a
        exact Nat.mul_comm _ _
      rw [sc,← filterBit]
      have t := Nat.mul_le_mul_left ans.length (hs p hgp)
      have e1 : C * ans.length * (ans.filter (badA p)).length =
          ans.length * (C * (ans.filter (badA p)).length) := by
        rw [Nat.mul_comm C,Nat.mul_assoc]
      have e2 : ans.length * (e p * ans.length) = e p * (ans.length * ans.length) := by
        rw [Nat.mul_left_comm]
      rw [e1]
      rw [e2] at t
      exact Nat.le_trans t (Nat.le_add_left _ _)
    · cases hw : look M (p,false) with
      | none =>
        have now : ∀ a, phi ans gated passA badA C (((p,true),a)::M) p =
            bit (badA p a) * (C * (ans.filter (passA p)).length) := by
          intro a
          unfold phi
          simp only [hgp,if_true,other,here,hw]
          cases badA p a <;> simp [bit]
        simp only [now]
        have sc : sumN ans (fun a => bit (badA p a) * (C * (ans.filter (passA p)).length)) =
            (C * (ans.filter (passA p)).length) * sumN ans (fun a => bit (badA p a)) := by
          rw [← sumScale]
          congr 1
          funext a
          exact Nat.mul_comm _ _
        rw [sc,← filterBit,Nat.mul_assoc]
        exact Nat.le_trans (hg p hgp) (Nat.le_add_left _ _)
      | some b =>
        have now : ∀ a, phi ans gated passA badA C (((p,true),a)::M) p =
            bit (badA p a) * (if passA p b then C * ans.length else 0) := by
          intro a
          unfold phi
          simp only [hgp,if_true,other,here,hw]
          cases passA p b <;> cases badA p a <;> simp [bit]
        have was : phi ans gated passA badA C M p =
            if passA p b then C * (ans.filter (badA p)).length else 0 := by
          unfold phi
          simp only [hgp,if_true,fresh,hw]
        simp only [now]
        have sc : sumN ans (fun a => bit (badA p a) * (if passA p b then C * ans.length else 0)) =
            (if passA p b then C * ans.length else 0) * sumN ans (fun a => bit (badA p a)) := by
          rw [← sumScale]
          congr 1
          funext a
          exact Nat.mul_comm _ _
        rw [sc,← filterBit,was]
        cases passA p b
        · simp
        · simp only [if_true]
          have e1 : C * ans.length * (ans.filter (badA p)).length =
              ans.length * (C * (ans.filter (badA p)).length) := by
            rw [Nat.mul_comm C,Nat.mul_assoc]
          rw [e1]
          exact Nat.le_add_right _ _

omit [DecidableEq P] in
theorem sumOff (l : List P) (f g : P → Nat) (h : ∀ x ∈ l, f x = g x) : sumN l f = sumN l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [sumCons,sumCons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

omit [DecidableEq P] in
/-- Two functions that differ at one point of a list without repeats. -/
theorem sumOne (l : List P) (nd : l.Nodup) (p : P) (hp : p ∈ l) (f g : P → Nat)
    (h : ∀ x ∈ l, x ≠ p → f x = g x) : sumN l f + g p = sumN l g + f p := by
  induction l with
  | nil => cases hp
  | cons x l ih =>
    rw [sumCons,sumCons]
    have ndl := (List.nodup_cons.mp nd).2
    have nx := (List.nodup_cons.mp nd).1
    cases List.mem_cons.mp hp with
    | inl e =>
      subst e
      have rest := sumOff l f g (fun y hy => h y (by simp [hy]) (fun e => nx (e ▸ hy)))
      omega
    | inr m =>
      have t := ih ndl m (fun y hy ne => h y (by simp [hy]) ne)
      have hx := h x (by simp) (fun e => nx (e ▸ m))
      omega

/-- The union bound with debts. `Ψ` covers what any attempts without
repeats owe in the memo. Then `C |ans|` times the tapes that end with an
attempt in error is at most `Ψ` for each tape, plus `|ans|` times the
cost of the run summed over the tapes. -/
theorem sidesFrom (e : P → Nat)
    (hg : ∀ p, gated p = true → C * ((ans.filter (passA p)).length *
      (ans.filter (badA p)).length) ≤ e p * (ans.length * ans.length))
    (hs : ∀ p, gated p = false → C * (ans.filter (badA p)).length ≤ e p * ans.length)
    (s : Strat (P × Bool) A) (M : List ((P × Bool) × A)) (n : Nat) (Ψ : Nat)
    (good : ∀ ps : List P, ps.Nodup → sumN ps (phi ans gated passA badA C M) ≤ Ψ) :
    C * ans.length * ((seqs ans n).filter (fun t => errL gated passA badA (run s M t))).length ≤
      Ψ * ans.length^n + ans.length * sumN (seqs ans n) (fun t => cost (fun q => e q.1) s M t) := by
  -- a run that ends where it stands
  have stop : ∀ (M : List ((P × Bool) × A)) (Ψ : Nat) (n : Nat),
      (∀ ps : List P, ps.Nodup → sumN ps (phi ans gated passA badA C M) ≤ Ψ) →
      C * ans.length * ((seqs ans n).filter (fun _ => errL gated passA badA M)).length ≤
        Ψ * ans.length^n := by
    intro M Ψ n good
    cases h : errL gated passA badA M
    · rw [filterNone]
      simp
    · rw [filterAll,seqsLen]
      obtain ⟨x,_,hx⟩ := List.any_eq_true.mp h
      have one := good [x.1.1] (by simp)
      rw [sumCons] at one
      rw [phiErr ans gated passA badA C M x.1.1 hx] at one
      have z : sumN ([] : List P) (phi ans gated passA badA C M) = 0 := rfl
      rw [z,Nat.add_zero] at one
      exact Nat.mul_le_mul_right _ one
  induction s generalizing M n Ψ with
  | done =>
    have e1 : (fun t : List A => errL gated passA badA (run (.done : Strat (P × Bool) A) M t)) =
        fun _ => errL gated passA badA M := rfl
    rw [e1]
    exact Nat.le_trans (stop M Ψ n good) (Nat.le_add_right _ _)
  | ask q k ih =>
    cases hl : look M q with
    | some a =>
      have e1 : (fun t : List A => errL gated passA badA (run (.ask q k) M t)) =
          fun t => errL gated passA badA (run (k a) M t) :=
        funext (fun t => by rw [runSome q k M t a hl])
      have e2 : (fun t : List A => cost (fun q => e q.1) (.ask q k) M t) =
          fun t => cost (fun q => e q.1) (k a) M t :=
        funext (fun t => by rw [costSome _ q k M t a hl])
      rw [e1,e2]
      exact ih a M n Ψ good
    | none =>
      cases n with
      | zero =>
        have e1 : (seqs ans 0).filter (fun t => errL gated passA badA (run (.ask q k) M t)) =
            (seqs ans 0).filter (fun _ => errL gated passA badA M) := by
          simp only [seqs,List.filter_cons,List.filter_nil,runNil q k M hl]
        rw [e1]
        exact Nat.le_trans (stop M Ψ 0 good) (Nat.le_add_right _ _)
      | succ n =>
        have N := ans.length
        have owed := good [q.1] (by simp)
        rw [sumCons] at owed
        have z : sumN ([] : List P) (phi ans gated passA badA C M) = 0 := rfl
        rw [z,Nat.add_zero] at owed
        -- the debts after the answer `a`
        let Ψ' : A → Nat := fun a =>
          Ψ - phi ans gated passA badA C M q.1 + phi ans gated passA badA C ((q,a)::M) q.1
        have good' : ∀ a, ∀ ps : List P, ps.Nodup →
            sumN ps (phi ans gated passA badA C ((q,a)::M)) ≤ Ψ' a := by
          intro a ps nd
          by_cases hp : q.1 ∈ ps
          · have t := sumOne ps nd q.1 hp (phi ans gated passA badA C ((q,a)::M))
              (phi ans gated passA badA C M)
              (fun x _ ne => phiOther ans gated passA badA C M q a x ne)
            have g := good ps nd
            show _ ≤ Ψ - phi ans gated passA badA C M q.1 +
              phi ans gated passA badA C ((q,a)::M) q.1
            omega
          · have t := sumOff ps (phi ans gated passA badA C ((q,a)::M))
              (phi ans gated passA badA C M)
              (fun x hx => phiOther ans gated passA badA C M q a x (fun e => hp (e ▸ hx)))
            have g := good (q.1::ps) (List.nodup_cons.mpr ⟨hp,nd⟩)
            rw [sumCons] at g
            show _ ≤ Ψ - phi ans gated passA badA C M q.1 +
              phi ans gated passA badA C ((q,a)::M) q.1
            omega
        have each : ∀ a, C * ans.length * ((seqs ans n).filter (fun t =>
            errL gated passA badA (run (k a) ((q,a)::M) t))).length ≤
            Ψ' a * ans.length^n + ans.length * sumN (seqs ans n)
              (fun t => cost (fun q => e q.1) (k a) ((q,a)::M) t) :=
          fun a => ih a ((q,a)::M) n (Ψ' a) (good' a)
        have lhs : ((seqs ans (n+1)).filter (fun t =>
            errL gated passA badA (run (.ask q k) M t))).length =
            sumN ans (fun a => ((seqs ans n).filter (fun t =>
              errL gated passA badA (run (k a) ((q,a)::M) t))).length) := by
          rw [seqsFilter]
          congr 1
          funext a
          congr 2
          funext t
          rw [runCons q k M a t hl]
        have rhs : sumN (seqs ans (n+1)) (fun t => cost (fun q => e q.1) (.ask q k) M t) =
            ans.length * (e q.1 * ans.length^n) +
              sumN ans (fun a => sumN (seqs ans n)
                (fun t => cost (fun q => e q.1) (k a) ((q,a)::M) t)) := by
          rw [seqsSum]
          have inner : (fun a => sumN (seqs ans n)
              (fun t => cost (fun q => e q.1) (.ask q k) M (a::t))) =
              fun a => e q.1 * ans.length^n + sumN (seqs ans n)
                (fun t => cost (fun q => e q.1) (k a) ((q,a)::M) t) := by
            funext a
            have c : (fun t => cost (fun q => e q.1) (.ask q k) M (a::t)) =
                fun t => e q.1 + cost (fun q => e q.1) (k a) ((q,a)::M) t :=
              funext (fun t => by rw [costCons _ q k M a t hl])
            rw [c,sumAdd,sumConst,seqsLen,Nat.mul_comm]
          rw [inner,sumAdd,sumConst]
        rw [lhs,rhs,← sumScale]
        have total := sumLe ans _ _ (fun a _ => each a)
        refine Nat.le_trans total ?_
        rw [sumAdd,sumScale]
        have debts : sumN ans (fun a => Ψ' a * ans.length^n) ≤
            Ψ * ans.length^(n+1) + ans.length * (ans.length * (e q.1 * ans.length^n)) := by
          have st := phiStep ans gated passA badA C e hg hs M q hl
          have sp : sumN ans (fun a => Ψ' a * ans.length^n) =
              ans.length^n * sumN ans Ψ' := by
            rw [← sumScale]
            congr 1
            funext a
            exact Nat.mul_comm _ _
          have sm : sumN ans Ψ' = ans.length * (Ψ - phi ans gated passA badA C M q.1) +
              sumN ans (fun a => phi ans gated passA badA C ((q,a)::M) q.1) := by
            show sumN ans (fun a => Ψ - phi ans gated passA badA C M q.1 +
              phi ans gated passA badA C ((q,a)::M) q.1) = _
            rw [sumAdd,sumConst]
          have le1 : sumN ans Ψ' ≤ ans.length * Ψ + e q.1 * (ans.length * ans.length) := by
            rw [sm]
            have back : ans.length * (Ψ - phi ans gated passA badA C M q.1) +
                ans.length * phi ans gated passA badA C M q.1 = ans.length * Ψ := by
              rw [← Nat.mul_add,Nat.sub_add_cancel owed]
            omega
          rw [sp]
          refine Nat.le_trans (Nat.mul_le_mul_left _ le1) ?_
          rw [Nat.mul_add]
          apply Nat.add_le_add
          · apply Nat.le_of_eq
            rw [Nat.pow_succ]
            ac_rfl
          · apply Nat.le_of_eq
            ac_rfl
        rw [Nat.mul_add]
        omega

/-- A run from the empty memo on the empty tape asks nothing. -/
theorem runEmpty (s : Strat (P × Bool) A) : run s [] [] = [] := by
  cases s with
  | done => rfl
  | ask q k => exact runNil q k [] rfl

/-- From the empty memo. `c` times the tapes on which the memo ends with
an attempt in error is at most the sum over the tapes of the charges of
the sides first asked: `e p` for either side of the attempt at `p`. -/
theorem sidesCost (e : P → Nat)
    (hg : ∀ p, gated p = true → C * ((ans.filter (passA p)).length *
      (ans.filter (badA p)).length) ≤ e p * (ans.length * ans.length))
    (hs : ∀ p, gated p = false → C * (ans.filter (badA p)).length ≤ e p * ans.length)
    (s : Strat (P × Bool) A) (n : Nat) :
    C * ((seqs ans n).filter (fun t => errL gated passA badA (run s [] t))).length ≤
      sumN (seqs ans n) (fun t => cost (fun q => e q.1) s [] t) := by
  have t := sidesFrom ans gated passA badA C e hg hs s [] n 0 (by
    intro ps _
    rw [sumOff ps _ (fun _ => 0) (fun x _ => phiNil ans gated passA badA C x),sumConst]
    simp)
  rw [Nat.zero_mul,Nat.zero_add] at t
  cases hN : ans.length with
  | zero =>
    have none : ((seqs ans n).filter (fun t => errL gated passA badA (run s [] t))).length = 0 := by
      have e0 : ans = [] := List.eq_nil_of_length_eq_zero hN
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro tape ht
      have em : tape = [] := by
        cases tape with
        | nil => rfl
        | cons x xs =>
          have m := seqsMem ans n _ ht x (by simp)
          rw [e0] at m
          cases m
      rw [em,runEmpty]
      simp [errL]
    rw [none]
    simp
  | succ k =>
    rw [hN] at t
    have pos : 0 < k+1 := Nat.succ_pos k
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc,Nat.mul_comm (k+1) C]
    exact t

/-- At most `T` asks of sides, the charge of every point at most `E`:
the tapes that end with an attempt in error are at most `T * E / c`. -/
theorem sidesMax (e : P → Nat) (E : Nat) (he : ∀ p, e p ≤ E)
    (hg : ∀ p, gated p = true → C * ((ans.filter (passA p)).length *
      (ans.filter (badA p)).length) ≤ e p * (ans.length * ans.length))
    (hs : ∀ p, gated p = false → C * (ans.filter (badA p)).length ≤ e p * ans.length)
    (s : Strat (P × Bool) A) (T : Nat) (w : Within s T) (n : Nat) :
    C * ((seqs ans n).filter (fun t => errL gated passA badA (run s [] t))).length ≤
      T * E * (seqs ans n).length := by
  have t := sidesCost ans gated passA badA C e hg hs s n
  have u := sumLe (seqs ans n) _ (fun _ => T * E)
    (fun tape _ => costWithin (fun q : P × Bool => e q.1) E (fun q => he q.1) s T w [] tape)
  rw [sumConst] at u
  rw [Nat.mul_comm (T*E)]
  exact Nat.le_trans t u

end Sides

/-! ### From the one-oracle errors -/

section Mix
variable [DecidableEq P]
variable (ans : List A) (gated : P → Bool) (mix : P → A → A → A)

/-- The answer of the attempt at `p` that the two sides make: the
challenge side's answer with the work side's word, once both are there.
A point that is not gated has its challenge side's answer. -/
def asmP (M : List ((P × Bool) × A)) (p : P) : Option A :=
  if gated p then
    match look M (p,false), look M (p,true) with
    | some b, some a => some (mix p b a)
    | _, _ => none
  else look M (p,true)

/-- The one-oracle memo that a two-oracle memo makes. -/
def asm (M : List ((P × Bool) × A)) : List (P × A) :=
  M.filterMap (fun e => (asmP gated mix M e.1.1).map (fun x => (e.1.1,x)))

theorem asmMem (M : List ((P × Bool) × A)) (p : P) (x : A) (h : (p,x) ∈ asm gated mix M) :
    asmP gated mix M p = some x ∧ ∃ e ∈ M, e.1.1 = p := by
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp h
  cases ha : asmP gated mix M e.1.1 with
  | none => rw [ha] at eq; cases eq
  | some y =>
    rw [ha] at eq
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨e1,e2⟩ := eq
    subst e1
    subst e2
    exact ⟨ha,e,he,rfl⟩

/-- Every answer of the assembled memo is an answer, if the sides' are
and `mix` keeps the answers. -/
theorem asmAns (closed : ∀ p, ∀ b ∈ ans, ∀ a ∈ ans, mix p b a ∈ ans)
    (M : List ((P × Bool) × A)) (from_tape : ∀ e ∈ M, e.2 ∈ ans) :
    ∀ pa ∈ asm gated mix M, pa.2 ∈ ans := by
  intro pa hpa
  obtain ⟨p,x⟩ := pa
  obtain ⟨hx,_⟩ := asmMem gated mix M p x hpa
  unfold asmP at hx
  cases hg : gated p
  · simp only [hg,Bool.false_eq_true,if_false] at hx
    exact from_tape _ (lookMem M _ x hx)
  · simp only [hg,if_true] at hx
    cases hw : look M (p,false) with
    | none => simp [hw] at hx
    | some b =>
      cases hc : look M (p,true) with
      | none => simp [hw,hc] at hx
      | some a =>
        simp only [hw,hc,Option.some.injEq] at hx
        subst hx
        exact closed p b (from_tape _ (lookMem M _ b hw)) a (from_tape _ (lookMem M _ a hc))

variable (passA badO : P → A → Bool) (bad : P → A → Bool)

/-- An error of the assembled memo is an attempt in error. -/
theorem asmErr (factor : ∀ p b a, bad p (mix p b a) = (passA p b && badO p a))
    (plain : ∀ p, gated p = false → ∀ a, bad p a = badO p a)
    (M : List ((P × Bool) × A)) (h : hasBad bad (asm gated mix M) = true) :
    errL gated passA badO M = true := by
  unfold hasBad at h
  obtain ⟨pa,hpa,hb⟩ := List.any_eq_true.mp h
  obtain ⟨p,x⟩ := pa
  obtain ⟨hx,e,he,ep⟩ := asmMem gated mix M p x hpa
  apply List.any_eq_true.mpr
  refine ⟨e,he,?_⟩
  rw [ep]
  unfold asmP at hx
  unfold errP
  cases hg : gated p
  · simp only [hg,Bool.false_eq_true,if_false] at hx ⊢
    rw [hx]
    show badO p x = true
    rw [← plain p hg x]
    exact hb
  · simp only [hg,if_true] at hx ⊢
    cases hw : look M (p,false) with
    | none => simp [hw] at hx
    | some b =>
      cases hc : look M (p,true) with
      | none => simp [hw,hc] at hx
      | some a =>
        simp only [hw,hc,Option.some.injEq] at hx ⊢
        subst hx
        rw [← factor]
        exact hb

omit [DecidableEq P] in
theorem countProd (f g : A → Bool) :
    (ans.filter f).length * (ans.filter g).length =
      sumN ans (fun b => sumN ans (fun a => bit (f b && g a))) := by
  rw [filterBit ans f,filterBit ans g,Nat.mul_comm,← sumScale]
  congr 1
  funext b
  cases f b
  · have z : (fun a => bit (false && g a)) = fun _ : A => 0 := by
      funext a
      simp [bit]
    rw [z,sumConst]
    simp [bit]
  · have z : (fun a => bit (true && g a)) = fun a => bit (g a) := by
      funext a
      simp
    rw [z]
    simp [bit]

/-- The two-oracle theorem from the one-oracle bound. `bad` is the error
of the one-oracle model, with `c * (errors at p) ≤ e p * (answers)`. If
it factors through `mix` into the work side's gate and the challenge
side's error, and `mix p`, over the pairs of answers, takes every answer
equally often, then the tapes on which the assembled memo has an error
are at most the sum of the charges of the sides first asked. -/
theorem mixCost (C : Nat) (e : P → Nat)
    (bound : ∀ p, C * (ans.filter (bad p)).length ≤ e p * ans.length)
    (factor : ∀ p b a, bad p (mix p b a) = (passA p b && badO p a))
    (plain : ∀ p, gated p = false → ∀ a, bad p a = badO p a)
    (unif : ∀ p, gated p = true → sumN ans (fun b => sumN ans (fun a => bit (bad p (mix p b a)))) =
      ans.length * (ans.filter (bad p)).length)
    (s : Strat (P × Bool) A) (n : Nat) :
    C * ((seqs ans n).filter (fun t => hasBad bad (asm gated mix (run s [] t)))).length ≤
      sumN (seqs ans n) (fun t => cost (fun q => e q.1) s [] t) := by
  have hg : ∀ p, gated p = true → C * ((ans.filter (passA p)).length *
      (ans.filter (badO p)).length) ≤ e p * (ans.length * ans.length) := by
    intro p gp
    rw [countProd]
    have same : (fun b => sumN ans (fun a => bit (passA p b && badO p a))) =
        fun b => sumN ans (fun a => bit (bad p (mix p b a))) := by
      funext b
      congr 1
      funext a
      rw [factor]
    rw [same,unif p gp]
    have t := Nat.mul_le_mul_left ans.length (bound p)
    have e1 : C * (ans.length * (ans.filter (bad p)).length) =
        ans.length * (C * (ans.filter (bad p)).length) := by rw [Nat.mul_left_comm]
    have e2 : ans.length * (e p * ans.length) = e p * (ans.length * ans.length) := by
      rw [Nat.mul_left_comm]
    rw [e1]
    rw [e2] at t
    exact t
  have hs : ∀ p, gated p = false → C * (ans.filter (badO p)).length ≤ e p * ans.length := by
    intro p gp
    have same : badO p = bad p := funext (fun a => (plain p gp a).symm)
    rw [same]
    exact bound p
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (sidesCost ans gated passA badO C e hg hs s n)
  -- the tapes with an assembled error are among those with an attempt in error
  have sub : ∀ l : List (List A), (l.filter (fun t => hasBad bad (asm gated mix (run s [] t)))).length ≤
      (l.filter (fun t => errL gated passA badO (run s [] t))).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl _
    | cons t l ih =>
      rw [List.filter_cons,List.filter_cons]
      cases h : hasBad bad (asm gated mix (run s [] t))
      · simp only [Bool.false_eq_true,if_false]
        cases errL gated passA badO (run s [] t)
        · simpa using ih
        · simp only [if_true,List.length_cons]
          omega
      · have t2 := asmErr gated mix passA badO bad factor plain _ h
        simp only [t2,if_true,List.length_cons]
        omega
  exact sub _

/-- At most `T` asks of sides and every charge at most `E`. -/
theorem mixMax (C : Nat) (e : P → Nat) (E : Nat) (he : ∀ p, e p ≤ E)
    (bound : ∀ p, C * (ans.filter (bad p)).length ≤ e p * ans.length)
    (factor : ∀ p b a, bad p (mix p b a) = (passA p b && badO p a))
    (plain : ∀ p, gated p = false → ∀ a, bad p a = badO p a)
    (unif : ∀ p, gated p = true → sumN ans (fun b => sumN ans (fun a => bit (bad p (mix p b a)))) =
      ans.length * (ans.filter (bad p)).length)
    (s : Strat (P × Bool) A) (T : Nat) (w : Within s T) (n : Nat) :
    C * ((seqs ans n).filter (fun t => hasBad bad (asm gated mix (run s [] t)))).length ≤
      T * E * (seqs ans n).length := by
  have t := mixCost ans gated mix passA badO bad C e bound factor plain unif s n
  have u := sumLe (seqs ans n) _ (fun _ => T * E)
    (fun tape _ => costWithin (fun q : P × Bool => e q.1) E (fun q => he q.1) s T w [] tape)
  rw [sumConst] at u
  rw [Nat.mul_comm (T*E)]
  exact Nat.le_trans t u

end Mix

/-! ### Words in products -/

section Slots
variable {B : Type}

/-- `m` takes every answer equally often over the pairs of answers. -/
def Unif (xs : List A) (m : A → A → A) : Prop :=
  ∀ g : A → Nat, sumN xs (fun b => sumN xs (fun a => g (m b a))) = xs.length * sumN xs g

def Closed (xs : List A) (m : A → A → A) : Prop := ∀ b ∈ xs, ∀ a ∈ xs, m b a ∈ xs

theorem sumPairs (xs : List A) (ys : List B) (g : A × B → Nat) :
    sumN (pairs xs ys) g = sumN xs (fun x => sumN ys (fun y => g (x,y))) := by
  unfold pairs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sumAppend,sumMap,ih,sumCons]

theorem sumSwap (xs : List A) (ys : List B) (g : A → B → Nat) :
    sumN xs (fun x => sumN ys (fun y => g x y)) = sumN ys (fun y => sumN xs (fun x => g x y)) := by
  induction xs with
  | nil =>
    have z : sumN ys (fun _ => 0) = 0 := by rw [sumConst]; simp
    exact z.symm
  | cons x xs ih =>
    simp only [sumCons]
    rw [ih,sumAdd]

theorem memPairs (xs : List A) (ys : List B) (x : A) (y : B) :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  unfold pairs
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,v,hv,rfl,rfl⟩
    exact ⟨hu,hv⟩
  · rintro ⟨hx,hy⟩
    exact ⟨x,hx,y,hy,rfl,rfl⟩

/-- The word is the first coordinate. -/
theorem unifFst (xs : List A) (ys : List B) :
    Unif (pairs xs ys) (fun b a : A × B => (b.1,a.2)) := by
  intro g
  rw [sumPairs,pairSize]
  have inner : ∀ x : A, sumN ys (fun y => sumN (pairs xs ys) (fun a => g ((x,y).1,a.2))) =
      ys.length * (xs.length * sumN ys (fun y' => g (x,y'))) := by
    intro x
    have c : (fun y : B => sumN (pairs xs ys) (fun a => g ((x,y).1,a.2))) =
        fun _ => xs.length * sumN ys (fun y' => g (x,y')) := by
      funext y
      rw [sumPairs]
      show sumN xs (fun _ => sumN ys (fun y' => g (x,y'))) = _
      rw [sumConst]
    rw [c,sumConst]
  rw [sumOff' xs _ _ (fun x _ => inner x)]
  rw [sumPairs]
  have sc : sumN xs (fun x => ys.length * (xs.length * sumN ys (fun y' => g (x,y')))) =
      xs.length * ys.length * sumN xs (fun x => sumN ys (fun y' => g (x,y'))) := by
    rw [← sumScale]
    congr 1
    funext x
    simp only [Nat.mul_assoc,Nat.mul_left_comm]
  exact sc
where
  sumOff' (l : List A) (f g : A → Nat) (h : ∀ x ∈ l, f x = g x) : sumN l f = sumN l g := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [sumCons,sumCons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem closedFst (xs : List A) (ys : List B) :
    Closed (pairs xs ys) (fun b a : A × B => (b.1,a.2)) := by
  intro b hb a ha
  obtain ⟨b1,b2⟩ := b
  obtain ⟨a1,a2⟩ := a
  exact (memPairs xs ys b1 a2).mpr ⟨((memPairs xs ys b1 b2).mp hb).1,((memPairs xs ys a1 a2).mp ha).2⟩

/-- The word is inside the first coordinate. -/
theorem unifL (xs : List A) (ys : List B) (m : A → A → A) (h : Unif xs m) :
    Unif (pairs xs ys) (fun b a : A × B => (m b.1 a.1,a.2)) := by
  intro g
  rw [sumPairs,pairSize]
  -- sum over b = (x,y), a = (x',y'): g (m x x', y')
  have step1 : sumN xs (fun x => sumN ys (fun y =>
      sumN (pairs xs ys) (fun a => g (m (x,y).1 a.1,a.2)))) =
      ys.length * sumN ys (fun y' => sumN xs (fun x => sumN xs (fun x' => g (m x x',y')))) := by
    have c : ∀ x : A, sumN ys (fun y : B => sumN (pairs xs ys) (fun a => g (m (x,y).1 a.1,a.2))) =
        ys.length * sumN xs (fun x' => sumN ys (fun y' => g (m x x',y'))) := by
      intro x
      have c2 : (fun y : B => sumN (pairs xs ys) (fun a => g (m (x,y).1 a.1,a.2))) =
          fun _ => sumN xs (fun x' => sumN ys (fun y' => g (m x x',y'))) := by
        funext y
        rw [sumPairs]
      rw [c2,sumConst]
    have e1 : (fun x => sumN ys (fun y : B =>
        sumN (pairs xs ys) (fun a => g (m (x,y).1 a.1,a.2)))) =
        fun x => ys.length * sumN xs (fun x' => sumN ys (fun y' => g (m x x',y'))) :=
      funext c
    rw [e1,sumScale]
    congr 1
    have e2 : (fun x => sumN xs (fun x' => sumN ys (fun y' => g (m x x',y')))) =
        fun x => sumN ys (fun y' => sumN xs (fun x' => g (m x x',y'))) := by
      funext x
      rw [sumSwap]
    rw [e2,sumSwap]
  rw [step1]
  have step2 : (fun y' : B => sumN xs (fun x => sumN xs (fun x' => g (m x x',y')))) =
      fun y' => xs.length * sumN xs (fun x => g (x,y')) := by
    funext y'
    exact h (fun x => g (x,y'))
  rw [step2,sumScale,sumPairs,sumSwap xs ys (fun x y => g (x,y))]
  simp only [Nat.mul_assoc,Nat.mul_left_comm]

theorem closedL (xs : List A) (ys : List B) (m : A → A → A) (h : Closed xs m) :
    Closed (pairs xs ys) (fun b a : A × B => (m b.1 a.1,a.2)) := by
  intro b hb a ha
  obtain ⟨b1,b2⟩ := b
  obtain ⟨a1,a2⟩ := a
  have hb' := (memPairs xs ys b1 b2).mp hb
  have ha' := (memPairs xs ys a1 a2).mp ha
  exact (memPairs xs ys _ a2).mpr ⟨h b1 hb'.1 a1 ha'.1,ha'.2⟩

/-- The word is inside the second coordinate. -/
theorem unifR (xs : List A) (ys : List B) (m : B → B → B) (h : Unif ys m) :
    Unif (pairs xs ys) (fun b a : A × B => (a.1,m b.2 a.2)) := by
  intro g
  rw [sumPairs,pairSize]
  have step1 : sumN xs (fun x => sumN ys (fun y =>
      sumN (pairs xs ys) (fun a => g (a.1,m (x,y).2 a.2)))) =
      xs.length * sumN xs (fun x' => sumN ys (fun y => sumN ys (fun y' => g (x',m y y')))) := by
    have c : ∀ x : A, sumN ys (fun y : B => sumN (pairs xs ys) (fun a => g (a.1,m (x,y).2 a.2))) =
        sumN xs (fun x' => sumN ys (fun y => sumN ys (fun y' => g (x',m y y')))) := by
      intro x
      have c2 : (fun y : B => sumN (pairs xs ys) (fun a => g (a.1,m (x,y).2 a.2))) =
          fun y => sumN xs (fun x' => sumN ys (fun y' => g (x',m y y'))) := by
        funext y
        rw [sumPairs]
      rw [c2,sumSwap]
    have e1 : (fun x => sumN ys (fun y : B =>
        sumN (pairs xs ys) (fun a => g (a.1,m (x,y).2 a.2)))) =
        fun _ => sumN xs (fun x' => sumN ys (fun y => sumN ys (fun y' => g (x',m y y')))) :=
      funext c
    rw [e1,sumConst]
  rw [step1]
  have step2 : (fun x' : A => sumN ys (fun y => sumN ys (fun y' => g (x',m y y')))) =
      fun x' => ys.length * sumN ys (fun y => g (x',y)) := by
    funext x'
    exact h (fun y => g (x',y))
  rw [step2,sumScale,sumPairs]
  simp only [Nat.mul_assoc]

theorem closedR (xs : List A) (ys : List B) (m : B → B → B) (h : Closed ys m) :
    Closed (pairs xs ys) (fun b a : A × B => (a.1,m b.2 a.2)) := by
  intro b hb a ha
  obtain ⟨b1,b2⟩ := b
  obtain ⟨a1,a2⟩ := a
  have hb' := (memPairs xs ys b1 b2).mp hb
  have ha' := (memPairs xs ys a1 a2).mp ha
  exact (memPairs xs ys a1 _).mpr ⟨ha'.1,h b2 hb'.2 a2 ha'.2⟩

/-- `Unif` in the form `mixCost` takes. -/
theorem unifBad (xs : List A) (m : A → A → A) (h : Unif xs m) (f : A → Bool) :
    sumN xs (fun b => sumN xs (fun a => bit (f (m b a)))) = xs.length * (xs.filter f).length := by
  rw [filterBit]
  exact h (fun a => bit (f a))

end Slots

#print axioms sidesFrom
#print axioms sidesCost
#print axioms sidesMax
#print axioms mixCost
#print axioms mixMax
#print axioms unifFst
#print axioms unifL
#print axioms unifR
end OracleSides
