/-
  W375, one extra layer of masked binary products
  Standalone Lean 4.36, import Std only. Run lean W375Layer.lean.

  Scope and interpretation
  ------------------------
  This is a local interactive reduction lemma and a separate local perfect
  simulation lemma. It proves neither the security of a signature nor that
  of Hinoki or BEEP. It does not connect Rust or a compiler to this model.
  See Layer.w375, Layer.exactSimulation and Layer.coupling for the results.

  Soundness. Take s to enumerate the field without repetitions. All draws
  are independent uniform elements of s. Condition on a fixed committed
  witness and all pad words, including possibly inconsistent triples.
  R is the true residual C+S at entry, with S = sum_i U_i (w_i V_i).
  The claimed sum T gives D0=T+S. The prover is allowed arbitrary errors
  u and v in its constant and quadratic messages, adapted to the prefix.
  transition derives the recurrence for the discrepancy from these errors.
  A nonzero R must be fixed before the first new challenge.

  At the terminal point U and V are the true folded operands (the latter
  includes w). A,B are errors in the two unmasked claims. Dm is the final
  discrepancy. The challenges are the sequence of 22 folding draws,
  then the triple comparison t and the child batching r. Eight independent
  coefficients follow, four for preexisting residuals z1..z4 and four for
  the new checks. We count even t=0 as continuing, whereas Rust rejects
  it. This only enlarges the set counted. Plays permits the prover to pick
  the triple words at the terminal node before t, which includes the case
  of words fixed earlier. The reported residual is tested exactly here.

  w375 counts accepting transcripts N among q^32 challenge sequences.
  For q = |s|, the inequality q*N <= 48*q^32 gives a local error <= 48/q.
  The final common batch contributes 1/q once, for both layers together.
  A nonzero earlier check by itself is handled by batchBound, even if R=0.
  Conditioning on prover coins gives the same bound for random strategies.
  This does not charge or prove the preceding reduction, other later
  batching, field embedding, Fiat-Shamir, grinding, or opening soundness.

  Simulation. Fix external coins and a prefix independent of the fresh pads.
  f takes the earlier masked messages in reverse order to the next clear
  field, and may be witness dependent. It includes the verifier interaction
  with fixed coins. tau takes the first 47 messages in forward order.
  There are 45 sumcheck pads, 2 primary operand pads and 2 alternate pads.
  The other two words are the products within the triples. send is a
  permutation of the 49-field tape (47+2). When tau=0 the last two values
  are discarded. The simulator samples uniform fields and does the same
  truncation. This argument does not condition on a concrete commitment
  that depends on the pads. Joint simulation with the opening remains a
  separate obligation. A sufficient composition interface would give a
  simulator for the remaining view from public information and the layer
  messages, including a consistent prefix, commitment and opening. Nothing
  here supplies that simulator. W375Joint.lean proves a conditional
  composition theorem for adaptive linear disclosures and lists the
  remaining hypotheses on the surrounding protocol.

  Source correspondence in halo2_proofs/src/plonk/hinoki
    proof/reductions/binary_sumcheck.rs
    pcs/gkr/transcript_masks.rs
    circuit/binary_circuit/projection/aligned.rs
  The last path needs a separate refinement proof for every compiled block.
-/

import Std
open Lean.Grind
namespace Layer
variable {F : Type} [Field F] [IsCharP F 2]

def quad (a b c x : F) := a + b*x + c*x*x
def small (k : Nat) (P : F → Prop) := ∃ xs : List F, xs.length ≤ k ∧ ∀ x, P x → x ∈ xs

theorem atMostTwo {a b c : F} (nz : ¬ (a=0 ∧ b=0 ∧ c=0)) :
    small 2 (fun x => quad a b c x=0) := by
  by_cases h : ∃ x, quad a b c x=0
  · obtain ⟨x,hx⟩ := h
    by_cases h : ∃ y, quad a b c y=0 ∧ y≠x
    · obtain ⟨y,hy,ne⟩ := h
      refine ⟨[x,y], by simp, ?_⟩
      intro z hz
      simp
      unfold quad at *
      grind
    · exact ⟨[x],by simp,by intro z hz; simp;grind⟩
  · exact ⟨[],by simp,by grind⟩

theorem atMostOne {a b : F} (nz : b ≠ 0) :
    small 1 (fun x => a+b*x=0) := by
  refine ⟨[b⁻¹*a], by simp, ?_⟩
  intro x hx
  have hi := Field.inv_mul_cancel nz
  simp
  grind

-- d is the current sum discrepancy. u,v are differences from true coefficients.
def step (d u v x : F) := x*d + u + v*x*(1+x)
theorem transition (a b c d u v x : F) :
    step (quad a b c 0 + quad a b c 1 + d) (a+u) (c+v) x + quad a b c x =
      step d u v x := by unfold step quad; grind
theorem roundBound (d u v : F) (hd : d≠0) : small 2 (fun x => step d u v x=0) := by
  have h : ¬ (u=0 ∧ d+v=0 ∧ v=0) := by grind
  have e : (fun x => step d u v x=0) = (fun x => quad u (d+v) v x=0) := by
    funext x; unfold quad step; grind
  rw [e]
  exact atMostTwo h

def check (a b c X Y z : F) := X*Y + a*Y + b*X + c + z
def comparePads (a' b' c c' t d e : F) := d*e+c+t*c'+a'*t*e+b'*d
theorem residuals (a b c a' b' c' t L R z : F) :
    check a b c (L+a) (R+b) z = (L*R+z)+(c+a*b) ∧
    comparePads a' b' c c' t (a+t*a') (b+b') = (c+a*b)+t*(c'+a'*b') := by
  unfold check comparePads
  grind

theorem sacrifice (e e' : F) (nz : e≠0) : small 1 (fun t => e+t*e'=0) := by
  by_cases h : e'=0
  · exact ⟨[],by simp,by grind⟩
  · have eq : (fun t => e+t*e'=0) = (fun t => e+e'*t=0) := by funext t;grind
    rw [eq];exact atMostOne h

-- D0 = S + T, Dm = claimed terminal product + U*V.
theorem merge (R D0 Dm U V A B : F) (bad : R≠0) (survived : D0≠0 → Dm≠0)
    (consistent : (U+A)*(V+B) = U*V+Dm) :
    small 2 (fun r => quad (R+D0) A B r=0) := by
  apply atMostTwo
  grind

theorem projected (s rho q w L u v : F) :
    s*(w*L+rho*q*u+rho*rho*q*w*v) =
    (s*w)*L + (s*rho)*q*u + rho*rho*q*(s*w)*v := by grind


-- Product of two multilinear restrictions in one coordinate.
theorem pairFold (a b c d x : F) :
    (a+x*(a+b))*(c+x*(c+d)) =
    step (a*c+b*d) (a*c) ((a+b)*(c+d)) x := by unfold step;grind

-- The deterministic carry expression uses addition in characteristic two.
theorem carry (a b c : Bool) :
    let bit := fun t : Bool => if t then (1:F) else (0:F)
    bit a + (bit a + bit b) * (bit a + bit c) =
    bit ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> simp <;> grind

-- The scaled projection computes the same contribution after unscaling.
theorem scaleCancel (s rho q w L u v : F) (hs : s ≠ 0) :
    s⁻¹*((s*w)*L + (s*rho)*q*u + rho*rho*q*(s*w)*v) =
    w*L+rho*q*u+rho*rho*q*w*v := by
  rw [← projected]
  have := Field.inv_mul_cancel hs
  grind

-- One hidden level adds a single independent lane scale z. The existing
-- weight has only x,y,xy terms. This identity does not validate the indexing
-- of a compiled template or imply that a second hidden level would work.
theorem sevenComponents (a b c d h x y z : F) :
    let w := a*x+b*y+c*x*y
    w + d*z + h*z*w =
      a*x + b*y + c*(x*y) + d*z +
      (h*a)*(z*x) + (h*b)*(z*y) + (h*c)*(z*x*y) := by
  dsimp
  grind


section Counts
variable {X : Type} [DecidableEq X]
def total (s : List X) (f : X → Nat) := (s.map f).sum
theorem split_count (s xs : List X) (f : X → Nat) (a b : Nat) (nd : s.Nodup)
    (base : ∀ x, x ∈ s → x ∉ xs → f x ≤ a) (worst : ∀ x, f x ≤ b) :
    total s f ≤ s.length*a + xs.length*b := by
  induction s generalizing xs with
  | nil => simp [total]
  | cons x s ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have split : total (x::s) f = f x + total s f := by simp [total]
    rw [split,List.length_cons,Nat.add_mul,Nat.one_mul]
    by_cases h : x ∈ xs
    · have aux := ih (xs.erase x) hd (by
        intro y ys hy
        by_cases he : y=x
        · subst y
          exact False.elim (hn ys)
        · exact base y (by simp [ys]) (by rwa [List.mem_erase_of_ne he] at hy))
      rw [List.length_erase_of_mem h] at aux
      have hlen : xs.length = xs.length-1+1 := by
        have : xs.length > 0 := List.length_pos_of_mem h
        omega
      have ee : xs.length*b=(xs.length-1)*b+b := by
        conv => lhs; rw [hlen,Nat.add_mul,Nat.one_mul]
      have := worst x
      omega
    · have := ih xs hd (by intro y ys;exact base y (by simp [ys]))
      have := base x (by simp) h
      omega

omit [DecidableEq X] in
theorem scale_count (s : List X) (f : X → Nat) (q : Nat) :
    total s (fun x => q * f x) = q * total s f := by
  induction s with
  | nil => simp [total]
  | cons x s ih => simp [total,Nat.mul_add] at *;omega

def cap (q n k hits : Nat) := hits ≤ q^n ∧ q*hits ≤ k*q^n
theorem draw (s : List X) (n k m : Nat) (f : X → Nat) (nd : s.Nodup)
    (worst : ∀ x, f x ≤ s.length^n)
    (h : small m (fun x => ¬cap s.length n k (f x))) :
    cap s.length (n+1) (k+m) (total s f) := by
  obtain ⟨xs,hx,hb⟩ := h
  let q := s.length
  have bnd := split_count s [] f (q^n) (q^n) nd (by intros;apply worst) worst
  have bnd2 := split_count s xs (fun x => q*f x) (k*q^n) (q*q^n) nd
    (by intro x _ hn; exact (Classical.byContradiction (fun bad => hn (hb x bad)) : cap q n k (f x)).2)
    (by intro x;exact Nat.mul_le_mul_left q (worst x))
  rw [scale_count] at bnd2
  unfold cap
  constructor
  · simpa [q,Nat.pow_succ',Nat.mul_comm] using bnd
  · calc
      _ ≤ q*(k*q^n)+xs.length*(q*q^n) := bnd2
      _ ≤ q*(k*q^n)+m*(q*q^n) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _
      _ = _ := by simp [q,Nat.pow_succ,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm]
end Counts

variable [DecidableEq F]
theorem terminal (s : List F) (nd : s.Nodup)
    (R D0 Dm U V A B err alt : F) (bad : R≠0) (survived : D0≠0 → Dm≠0)
    (g : F → F → Nat) (size : ∀ t r, g t r ≤ s.length^8)
    (ok : ∀ t r, ¬cap s.length 8 1 (g t r) →
       err+t*alt=0 ∧ (U+A)*(V+B)+U*V+Dm+err=0 ∧ quad (R+D0) A B r=0) :
    cap s.length 10 4 (total s (fun t => total s (g t))) := by
  apply draw s 9 3 1 _ nd
  · intro t
    have h := split_count s [] (g t) (s.length^8) (s.length^8) nd (by intros;apply size) (size t)
    simpa [Nat.pow_succ'] using h
  have dil : small 1 (fun t => err ≠ 0 ∧ err+t*alt=0) := by
    by_cases he : err=0
    · exact ⟨[],by simp,by simp [he]⟩
    · obtain ⟨xs,le,h⟩ := sacrifice err alt he
      exact ⟨xs,le,fun t p => h t p.2⟩
  obtain ⟨xs,hx,hh⟩ := dil
  refine ⟨xs,hx,?_⟩
  intro t h
  apply Classical.byContradiction
  intro ht
  apply h
  apply draw s 8 1 2 _ nd (size t)
  by_cases cons : (U+A)*(V+B) = U*V+Dm
  · obtain ⟨ys,hy,cover⟩ := merge R D0 Dm U V A B bad survived cons
    exact ⟨ys,hy,fun r fail => cover r (ok t r fail).2.2⟩
  · refine ⟨[],by simp,?_⟩
    intro r fail
    obtain ⟨hc,hp,_⟩ := ok t r fail
    have he : err=0 := by
      apply Classical.byContradiction
      intro ne
      exact ht (hh t ⟨ne,hc⟩)
    grind


-- Count every possible tuple of independent batching challenges.
def batch (s : List F) : List F → F → Nat
| [], p => if p=0 then 1 else 0
| v::vs, p => total s (fun x => batch s vs (p+v*x))

theorem batchBound (s : List F) (nd : s.Nodup) (vs : List F) (p : F) :
    batch s vs p ≤ s.length^vs.length ∧
    (¬cap s.length vs.length 1 (batch s vs p) → p=0 ∧ ∀ v ∈ vs, v=0) := by
  induction vs generalizing p with
  | nil =>
    by_cases h : p=0 <;> simp [h,batch,cap]
  | cons v vs ih =>
    rw [batch,List.length_cons]
    have up : ∀ x, batch s vs (p+v*x) ≤ s.length^vs.length := fun x => (ih _).1
    constructor
    · have h := split_count s [] _ (s.length^vs.length) (s.length^vs.length) nd
        (by intro x _ _;exact up x) up
      rw [Nat.pow_succ']
      simpa using h
    · intro fail
      by_cases prev : ∀ u ∈ vs, u=0
      · by_cases nz : v=0
        · by_cases hp : p=0
          · exact ⟨hp,by simp [nz];exact prev⟩
          · exfalso
            apply fail
            apply draw s vs.length 1 0 _ nd up
            refine ⟨[],by simp,?_⟩
            intro x h
            have hh := ((ih _).2 h).1
            grind
        · exfalso
          apply fail
          apply draw s vs.length 0 1 _ nd up
          obtain ⟨xs,le,hh⟩ := atMostOne (a:=p) nz
          refine ⟨xs,le,?_⟩
          intro x bad
          apply hh
          apply Classical.byContradiction
          intro hn
          have zero : ∀ ws : List F, (∀ u ∈ ws, u=0) → batch s ws (p+v*x)=0 := by
            intro ws hw
            induction ws with
            | nil => simp [batch,hn]
            | cons w ws rec =>
              have hw0 := hw w (by simp)
              have hz := rec (by intros u hu; exact hw u (by simp [hu]))
              have e : ∀ y : F, p+v*x+w*y=p+v*x := by intro y; grind
              rw [batch]
              have zeros : ∀ l : List F, total l (fun _ => 0)=0 := by
                intro l
                induction l with
                | nil => rfl
                | cons a l ih' => simp [total] at *; omega
              simpa only [e,hz] using zeros s
          exact bad (by simp [cap,zero vs prev])
      · exfalso
        apply fail
        apply draw s vs.length 1 0 _ nd up
        exact ⟨[],by simp,fun x h => (prev ((ih _).2 h).2).elim⟩


-- Check equations with arbitrary announcements d,e after t.
def allChecks (a b c aa bb cc U V A B Dm t d e : F) : Prop :=
   d = a+t*aa ∧ e=b+bb ∧ comparePads aa bb c cc t d e = 0 ∧
   check a b c ((U+A)+a) ((V+B)+b) (U*V+Dm) = 0

omit [DecidableEq F] in
theorem unfoldChecks (a b c aa bb cc U V A B Dm t d e : F)
    (h : allChecks a b c aa bb cc U V A B Dm t d e) :
    (c+a*b)+t*(cc+aa*bb)=0 ∧ (U+A)*(V+B)+U*V+Dm+(c+a*b)=0 := by
  obtain ⟨rfl,rfl,hc,hp⟩ := h
  have hh := residuals a b c aa bb cc t (U+A) (V+B) (U*V+Dm)
  grind

-- Count arbitrary adaptive strategies by the number of sumcheck rounds.
-- Each node branches over the same enumeration of independent uniforms.
inductive Plays (s : List F) (R D0 : F) : Nat → F → Nat → Prop where
| finish (Dm U V A B a b c aa bb cc : F) (d e : F → F) (g : F → F → Nat)
    (z1 z2 z3 z4 : F)
    (defn : ∀ t r, g t r =
      batch s [z1,z2,z3,z4,check a b c ((U+A)+a) ((V+B)+b) (U*V+Dm),
         d t+(a+t*aa),e t+(b+bb),comparePads aa bb c cc t (d t) (e t)]
        (quad (R+D0) A B r)) :
    Plays s R D0 0 Dm (total s (fun t => total s (g t)))
| more {n : Nat} (D u v : F) (f : F → Nat) (next : ∀ x, Plays s R D0 n (step D u v x) (f x)) :
    Plays s R D0 (n+1) D (total s f)

theorem bound {s : List F} (nd : s.Nodup) {R D0 D : F} {n N : Nat}
    (p : Plays s R D0 n D N) (bad : R ≠ 0) :
    N ≤ s.length^(n+10) ∧ ((D0≠0 → D≠0) → cap s.length (n+10) (2*n+4) N) := by
  induction p with
  | finish Dm U V A B a b c aa bb cc d e g z1 z2 z3 z4 defn =>
    have size : ∀ t r, g t r ≤ s.length^8 := by
      intro t r
      rw [defn]
      exact (batchBound s nd _ _).1
    have valid : ∀ t r, ¬cap s.length 8 1 (g t r) →
        allChecks a b c aa bb cc U V A B Dm t (d t) (e t) ∧ quad (R+D0) A B r=0 := by
      intro t r fail
      rw [defn] at fail
      obtain ⟨hp,zeros⟩ := (batchBound s nd _ _).2 fail
      have hd := zeros (d t+(a+t*aa)) (by simp)
      have he := zeros (e t+(b+bb)) (by simp)
      have h1 := zeros (comparePads aa bb c cc t (d t) (e t)) (by simp)
      have h2 := zeros (check a b c ((U+A)+a) ((V+B)+b) (U*V+Dm)) (by simp)
      unfold allChecks
      grind
    have upper : ∀ t, total s (g t) ≤ s.length^9 := by
      intro t
      have h := split_count s [] (g t) (s.length^8) (s.length^8) nd (by intros;apply size) (size t)
      simpa [Nat.pow_succ'] using h
    constructor
    · have h := split_count s [] (fun t => total s (g t)) (s.length^9) (s.length^9) nd
        (by intro t _ _;apply upper) upper
      simpa [Nat.pow_succ'] using h
    · intro hs
      apply terminal s nd R D0 Dm U V A B (c+a*b) (cc+aa*bb) bad hs g size
      intro t r hits
      obtain ⟨hc,hp⟩ := valid t r hits
      obtain ⟨h1,h2⟩ := unfoldChecks _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
      exact ⟨h1,h2,hp⟩
  | @more n D u v f next ih =>
    have upper : ∀ x, f x ≤ s.length^(n+10) := fun x => (ih x).1
    constructor
    · have h := split_count s [] f (s.length^(n+10)) (s.length^(n+10)) nd
        (by intro x _ _;apply upper) upper
      rw [show n+1+10=n+10+1 by omega,Nat.pow_succ']
      simpa using h
    · intro hs
      rw [show n+1+10=n+10+1 by omega, show 2*(n+1)+4=2*n+4+2 by omega]
      apply draw s (n+10) (2*n+4) 2 f nd upper
      by_cases h : D0=0
      · exact ⟨[],by simp, fun x fail => (fail ((ih x).2 (by simp [h]))).elim⟩
      · obtain ⟨xs,hlen,cover⟩ := roundBound D u v (hs h)
        refine ⟨xs,hlen,?_⟩
        intro x fail
        apply cover
        apply Classical.byContradiction
        intro hn
        exact fail ((ih x).2 (fun _ => hn))

theorem w375 {s : List F} (nd : s.Nodup) {R D0 : F} {N : Nat}
    (p : Plays s R D0 22 D0 N) (bad : R ≠ 0) :
    s.length*N ≤ 48*s.length^32 :=
  ((bound nd p bad).2 (fun x => x)).2


def encode (f : List F → F) (hist : List F) : List F → List F
| [] => []
| x::xs => let y := f hist + x; y :: encode f (y::hist) xs
def decode (f : List F → F) (hist : List F) : List F → List F
| [] => []
| y::ys => (y+f hist) :: decode f (y::hist) ys
omit [DecidableEq F] [IsCharP F 2] in
theorem sameLength (f : List F → F) (h xs : List F) :
    (encode f h xs).length = xs.length ∧ (decode f h xs).length = xs.length := by
  induction xs generalizing h with
  | nil => simp [encode,decode]
  | cons x xs ih => simp [encode,decode,(ih _).1,(ih _).2]

omit [DecidableEq F] in
theorem inverseStream (f : List F → F) (h xs : List F) :
    decode f h (encode f h xs) = xs ∧ encode f h (decode f h xs) = xs := by
  induction xs generalizing h with
  | nil => simp [encode,decode]
  | cons x xs ih =>
    have h1 : f h + x + f h = x := by grind
    have h2 : f h + (x + f h) = x := by grind
    simp [encode,decode,h1,h2,(ih _).1,(ih _).2]

-- Complete an aborted exchange with dummy randomness before truncating it.

def unitTau (t : F) := if t=0 then (1:F) else t
theorem tauNZ (t : F) : unitTau t ≠ 0 := by unfold unitTau; split <;> grind

abbrev Tape (F : Type) := List F × F × F
def send (f tau : List F → F) (p : Tape F) : Tape F :=
  let ys := encode f [] p.1
  let a := p.1[45]?.getD 0
  let b := p.1[46]?.getD 0
  (ys, a+unitTau (tau ys)*p.2.1, b+p.2.2)
def recover (f tau : List F → F) (m : Tape F) : Tape F :=
  let xs := decode f [] m.1
  let a := xs[45]?.getD 0
  let b := xs[46]?.getD 0
  (xs,(unitTau (tau m.1))⁻¹*(m.2.1+a), m.2.2+b)
theorem bijection (f tau : List F → F) (p : Tape F) :
    recover f tau (send f tau p) = p ∧ send f tau (recover f tau p) = p := by
  have hi := Field.inv_mul_cancel (tauNZ (tau (encode f [] p.1)))
  have hj := Field.inv_mul_cancel (tauNZ (tau p.1))
  rcases p with ⟨xs,x,y⟩
  simp only [send,recover,(inverseStream f [] xs).1,(inverseStream f [] xs).2]
  grind


-- Each message vector has exactly one preimage, independent of the
-- witness-specific clear-message rule. A simulator never needs to invert.
theorem exactSimulation (f tau : List F → F) (m : Tape F) (hm : m.1.length = 47) :
    ∃ p : Tape F, p.1.length = 47 ∧ send f tau p = m ∧
      ∀ p' : Tape F, send f tau p' = m → p' = p := by
  refine ⟨recover f tau m, ?_, (bijection f tau m).2, ?_⟩
  · exact (sameLength f [] m.1).2.trans hm
  · intro p' hp
    rw [← hp]
    exact (bijection f tau p').1.symm

-- A permutation couples two arbitrary clear-message functions with
-- identical public views, also after any common public postprocessing.
theorem coupling {View : Type} (post : Tape F → View) (f g tau : List F → F) (p : Tape F) :
    let q := recover g tau (send f tau p)
    q.1.length = p.1.length ∧ recover f tau (send g tau q) = p ∧
      post (send g tau q) = post (send f tau p) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact (sameLength g [] (send f tau p).1).2.trans (sameLength f [] p.1).1
  · rw [(bijection g tau (send f tau p)).2, (bijection f tau p).1]
    exact ⟨rfl,rfl⟩

-- This count is a property of the recorded benchmark fixture.
theorem shape : 2^21 < 3362528 ∧ 3362528 ≤ 2^22 ∧
    1+2*22+6 = 51 ∧ 1+2*22+4 = 49 := by decide

#print axioms w375
#print axioms exactSimulation
#print axioms coupling
end Layer
