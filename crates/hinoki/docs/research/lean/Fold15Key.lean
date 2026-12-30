/-
Fold15 • standalone Lean 4.24.0 • Std only
Run lean -DwarningAsError=true Fold15.lean

Start with Fold15.batchedFold15. Fix a pre-DEEP history, the received
rows, the input dot product and the evaluation domain. For each possible
challenge filter all messages by row agreement. The proof constructs one
exceptional set of six-sample blocks with mass at most 2^-250. Outside
it, even adaptive successful candidates satisfying the unbatched checks
give at most 7181 distinct challenges if the preceding state is false.
We retain 2L as a separate allowance in the 15-bit calculation.

The scalar model reads index bits low to high using the normalized
subspace recurrence. The four allowed tuples in geometry5 describe
the 97792-word fixture, padded to 100864 occupied coefficients. The
first DEEP map has eight lanes, followed by ordinary maps. Johnson
counts row agreements across all lanes, with no independence among rows.
The batchAll theorem bounds cancellation over the full ordered seven
weight space for up to 6233 nonzero residual lists, without choosing
a shared nonzero coordinate.

Scope and external obligations
* The model takes a characteristic-two field with a complete enumeration
  of size 2^128, distinct row points, nonzero normalizers, and an exhaustive
  duplicate-free message universe as inputs.
* Prove the Rust field, normalizer construction, padding and optimized
  encoders implement these maps. Connect the concrete Rust state to
  the modeled batched equation, successive inputs and tree switch.
* The work inequalities use independent, fresh trial draws. The abstract
  trials lemma does not prove Fiat-Shamir composition or oracle accounting.
  This file makes no whole-proof soundness or deployment claim.

The initial arithmetic and abstract lemmas are retained as intermediate
results. The final scalar theorem discharges their list, degree and
separation premises.
-/
import Std
/- Numerical certificates for fresh samples at each binary fold.
5x5 fixture in common/crates/hinoki/docs/research/beep-query-budget.md.
Agreement is raised FORWARD. The input threshold remains unchanged. -/
namespace AgreementLoss
def q : Nat := 2^128
def n : Nat := 524288
def a : Nat := 57523
def L : Nat := 6233
def fall (x : Nat) : Nat → Nat
| 0 => 1
| k+1 => fall x k * (x-k)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
def checks (s t g : Nat) : Prop :=
  let last := a+4*s
  let b := n-(a+s)
  -- Worst delta*n is at the FIRST output. t >= N+1.
  last < n ∧ 3 ≤ t ∧ b ≤ (t-2)*(s+1) ∧
  -- Retain the conservative 2L allowance.
  t-1+2*L ≤ 2^g ∧
  2^111 * fall last 35 ≤ fall n 35 ∧ fall n 34 < 2^111 * fall last 34
instance (s t g : Nat) : Decidable (checks s t g) := by unfold checks; infer_instance
theorem small : checks 1 233384 18 := by decide
theorem wide : checks 64 8192 15 := by decide
theorem tight : checks 171 2715 14 := by decide
theorem noExtraTerm : 8192-1 ≤ 2^13 ∧ 8192-1+2*L = 20657 := by decide
theorem threshold (s t g j : Nat) (ok : checks s t g) (hj : 1 ≤ j) :
    n-(a+j*s) ≤ (t-2)*(s+1) := by
  exact Nat.le_trans (Nat.sub_le_sub_left
    (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right s hj) a) n)
    ok.2.2.1

-- Interleaved Johnson overlap 6304 - 1. The same cap works as
-- thresholds grow by monotonicity of the underlying candidate sets.
theorem fixture :
    n * (a-6303) / (a*a-n*6303) = L ∧ n-a < n-6303 ∧
    (128 + 3*(128+10) + 2*19) = 580 ∧
    (580+111)/112 = 6 ∧ (580+114)/115 = 6 := by decide

-- Even discarding the entire t(t-1)(t-N) denominator, at most
-- 2^-249 per fresh sample block given epsilon <= (2^16/q)^6.
theorem deep : (q*L)^3 * (2^16)^6 * 2^249 ≤ q^6 := by decide

-- Pass from one threshold to the preceding one.
theorem backward (j s agreements : Nat) (h : a+(j+1)*s ≤ agreements) :
    a+j*s ≤ agreements-s := by
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

-- If the mean number of surviving ordered noncollinear triples is
-- bounded by the union numerator, convert to an exceptional-set bound.
theorem exceptional (bad all t N : Nat)
    (ht : 3 ≤ t) (hn : N+1 ≤ t)
    (triple : bad * (t*(t-1)*(t-N)) * q^6 ≤ all * ((q*L)^3 * (2^16)^6)) :
    bad * 2^249 ≤ all := by
  have hpos : 1 ≤ t*(t-1)*(t-N) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h := Nat.mul_le_mul_right (q^6) (Nat.mul_le_mul_left bad hpos)
  rw [Nat.mul_one] at h
  have k := Nat.mul_le_mul_right (2^249) (Nat.le_trans h triple)
  rw [Nat.mul_assoc all] at k
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^6 by decide)
  rw [Nat.mul_right_comm bad]
  exact Nat.le_trans k (Nat.mul_le_mul_left all deep)

#print axioms small
#print axioms wide
#print axioms tight
#print axioms threshold
#print axioms backward
#print axioms exceptional

/-- Bridge for the interactive proof. P is a pair of codewords satisfying
both DEEP responses and the full polynomial identity. C ranges over
post-fold codewords satisfying the unbatched checks. The lifting premise
is the required extraction property outside the bad set.
The claim premise is discharged by evaluation at 0 and 1. The extracted
pair can vary with the challenge and with the after-codeword. -/
theorem lift {P C : Type} (j s : Nat) (pre : P → Nat) (post : C → Nat)
    (consistent : C → Prop) (constrained oldClaim : P → Prop)
    (good : ∀ c, consistent c → a+(j+1)*s ≤ post c →
      ∃ p, constrained p ∧ post c ≤ pre p + s)
    (ends : ∀ p, constrained p → oldClaim p)
    (after : ∃ c, consistent c ∧ a+(j+1)*s ≤ post c) :
    ∃ p, oldClaim p ∧ a+j*s ≤ pre p := by
  obtain ⟨c,hc,h⟩ := after
  obtain ⟨p,hp,k⟩ := good c hc h
  exact ⟨p,ends p hp,by have r := backward j s _ h; omega⟩

-- Reproduce the upward-rounded Rust query solver for 35 draws.
def rounded (ag : Nat) : Nat → Nat × Nat
| 0 => (2^64,0)
| i+1 =>
  let (m,e) := rounded ag i
  let d := n-i
  let v := (m*(ag-i) + d-1)/d
  let shift := 64 - v.log2
  (v*2^shift,e+shift)
def passes (ag k : Nat) : Bool :=
  let p := rounded ag k
  decide (111 < p.2 ∨ (111 = p.2 ∧ p.1 = 2^64))
theorem roundedChecks :
    passes 57527 35 = true ∧ passes 57779 35 = true ∧
    passes 57779 34 = false ∧ passes 58207 35 = true := by decide
#print axioms lift
#print axioms roundedChecks
end AgreementLoss

/- Direct conditional argument, independent of a paper's numbering.
One fixed pre-DEEP history. xs enumerates distinct fold challenges
admitting at least one candidate AFTER unbatching. Choose one per x.
No restriction on how this choice depends on x or the DEEP points.
The abstract field and code interfaces below still require instantiation.
Fixture 019b33015, policy blob f810b8d723a61c4485fa5bc849f4202bd118a43a. -/
namespace Adaptive
open AgreementLoss
variable {X C V R : Type}

def sumN (l : List X) (f : X → Nat) := (l.map f).sum
def bit (b : Bool) : Nat := if b then 1 else 0
theorem addN (l : List X) (f g : X → Nat) :
    sumN l (fun x => f x + g x) = sumN l f + sumN l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumN,List.map_cons,List.sum_cons] at *
    omega
theorem capN (l : List X) (f : X → Nat) (b : Nat)
    (h : ∀ x ∈ l, f x ≤ b) : sumN l f ≤ l.length*b := by
  induction l with
  | nil => simp [sumN]
  | cons x l ih =>
    have u := ih (fun y hy => h y (by simp [hy]))
    have v := h x (by simp)
    simp only [sumN,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega
theorem floorN (l : List X) (f : X → Nat) (b : Nat)
    (h : ∀ x ∈ l, b ≤ f x) : l.length*b ≤ sumN l f := by
  induction l with
  | nil => simp [sumN]
  | cons x l ih =>
    have u := ih (fun y hy => h y (by simp [hy]))
    have v := h x (by simp)
    simp only [sumN,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega
theorem swapN (l : List X) (rs : List R) (f : X → R → Nat) :
    sumN l (fun x => sumN rs (f x)) = sumN rs (fun r => sumN l (fun x => f x r)) := by
  induction l with
  | nil =>
    have h := capN rs (fun _ => 0) 0 (by simp)
    change 0 = sumN rs (fun _ => 0)
    omega
  | cons x l ih =>
    change sumN rs (f x) + sumN l _ = sumN rs (fun r => f x r + sumN l (fun y => f y r))
    rw [addN,ih]

theorem single (l : List X) (p : X → Bool) (nd : l.Nodup)
    (uniq : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) :
    sumN l (fun x => bit (p x)) ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    change bit (p a) + sumN l _ ≤ 1
    cases e : p a with
    | false =>
      simp only [bit,Bool.false_eq_true,if_false,Nat.zero_add]
      exact ih ht (fun x hx y hy => uniq x (by simp [hx]) y (by simp [hy]))
    | true =>
      have z := capN l (fun x => bit (p x)) 0 (by
        intro x hx
        cases k : p x with
        | false => simp [bit,k]
        | true => exact False.elim (hn (uniq x (by simp [hx]) a (by simp) k e ▸ hx)))
      simp [bit] at *
      omega

/-- For any pre-sample candidate family, exclude fingerprint collisions
on interpolation residuals of triples. The sent function can be chosen
AFTER seeing the samples. Mix is interpolation at z through x and y. -/
theorem line (xs : List X) (cand : X → C) (allowed : X → C → Prop)
    (fp : C → V) (sent : X → V)
    (mix : X → X → X → C → C → C) (vmix : X → X → X → V → V → V)
    (comm : ∀ x y z u v, x ≠ y → fp (mix x y z u v) = vmix x y z (fp u) (fp v))
    (aff : ∀ x y z, x ≠ y → vmix x y z (sent x) (sent y) = sent z)
    (sep : ∀ x y z u v w, x ≠ y → allowed x u → allowed y v → allowed z w →
      fp (mix x y z u v) = fp w → mix x y z u v = w)
    (ok : ∀ z ∈ xs, allowed z (cand z) ∧ fp (cand z) = sent z)
    (x y : X) (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    ∀ z ∈ xs, mix x y z (cand x) (cand y) = cand z := by
  intro z hz
  apply sep x y z _ _ _ ne (ok x hx).1 (ok y hy).1 (ok z hz).1
  rw [comm _ _ _ _ _ ne,(ok x hx).2,(ok y hy).2,(ok z hz).2,aff _ _ _ ne]

/-- For any affine candidate line, either the inherited claim holds
or the difference quadratic has at most two distinct roots. Every
initially disagreeing row of the line has at most one match. -/
theorem adaptive (xs : List X) (nd : xs.Nodup) (cand : X → C)
    (mix : X → X → X → C → C → C)
    (aligned : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
      ∀ z ∈ xs, mix x y z (cand x) (cand y) = cand z)
    (hit : X → C → R → Bool) (rows : List R) (nr : rows.length = n)
    (j : Nat) (hj : j < 4)
    (cross : ∀ z ∈ xs, a+(j+1)*64 ≤ sumN rows (fun r => bit (hit z (cand z) r)))
    (old : (X → C) → Prop) (agree : (X → C) → R → Bool)
    (quadratic : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
      (∀ z ∈ xs, mix x y z (cand x) (cand y) = cand z) →
      xs.length ≤ 2 ∨ old (fun z => mix x y z (cand x) (cand y)))
    (unique : ∀ x y u v, x ≠ y → ∀ r ∈ rows,
      agree (fun z => mix x y z u v) r = false →
      ∀ z t, hit z (mix x y z u v) r = true → hit t (mix x y t u v) r = true → z = t) :
    xs.length ≤ 7181 ∨ ∃ f, old f ∧ a+j*64 ≤ sumN rows (fun r => bit (agree f r)) := by
  by_cases sm : xs.length ≤ 7181
  · exact .inl sm
  right
  obtain ⟨x,hx,y,hy,ne⟩ : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y := by
    cases xs with
    | nil => simp at sm
    | cons x l =>
      cases l with
      | nil => simp at sm
      | cons y l =>
        exact ⟨x,by simp,y,by simp,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩
  have eq := aligned x hx y hy ne
  let f := fun z => mix x y z (cand x) (cand y)
  refine ⟨f, (quadratic x hx y hy ne eq).resolve_left (by omega), ?_⟩
  let b := fun r => bit (agree f r)
  let h := fun z r => bit (hit z (f z) r)
  have lower := floorN xs (fun z => sumN rows (h z)) (a+(j+1)*64) (by
    intro z hz
    dsimp [h,f]
    rw [eq z hz]
    exact cross z hz)
  rw [swapN] at lower
  have upper : sumN rows (fun r => sumN xs (fun z => h z r)) ≤
      rows.length + (xs.length-1)*sumN rows b := by
    clear lower cross nr
    induction rows with
    | nil => simp [sumN]
    | cons r rs ih =>
      have tail := ih (fun i k u v d s hs => unique i k u v d s (by simp [hs]))
      have head : sumN xs (fun z => h z r) ≤ 1 + (xs.length-1)*b r := by
        cases e : agree f r with
        | true =>
          have c := capN xs (fun z => h z r) 1 (by intros; simp [h,bit]; split <;> omega)
          simp [b,e,bit]
          omega
        | false =>
          have c := single xs (fun z => hit z (f z) r) nd
            (fun z _ t _ => unique x y _ _ ne r (by simp) e z t)
          simpa [b,e,bit,h] using c
      simp only [sumN,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
      omega
  have t := Nat.le_trans lower upper
  rw [nr] at t
  change a+j*64 ≤ sumN rows b
  apply Nat.le_of_not_gt
  intro bad
  have m := Nat.mul_le_mul_left (xs.length-1) (show sumN rows b + 1 ≤ a+j*64 from bad)
  have p : xs.length * (a+j*64) = (xs.length-1)*(a+j*64) + (a+j*64) := by
    rw [← Nat.succ_mul, show (xs.length-1).succ = xs.length by omega]
  rw [Nat.mul_add,Nat.mul_one] at m
  rw [show a+(j+1)*64 = (a+j*64)+64 by omega,Nat.mul_add,p] at t
  unfold n a at *
  omega
#print axioms adaptive
end Adaptive

namespace Adaptive
open AgreementLoss
variable {S D : Type}
/-- Bad sampling event for the triple-separation premise of line.
D indexes nonzero interpolation residuals, fixed before the six draws.
S enumerates all six-tuples with their uniform multiplicities. -/
theorem separationBudget (samples : List S) (ds : List D)
    (size : samples.length = q^6) (count : ds.length ≤ (q*L)^3)
    (zero : S → D → Bool) (bad : S → Bool)
    (roots : ∀ d ∈ ds, sumN samples (fun s => bit (zero s d)) ≤ (2^16)^6)
    (witness : ∀ s ∈ samples, bad s = true → ∃ d ∈ ds, zero s d = true) :
    sumN samples (fun s => bit (bad s)) * 2^250 ≤ samples.length := by
  have pos (s : S) (l : List D) (e : ∃ d ∈ l, zero s d = true) :
      1 ≤ sumN l (fun d => bit (zero s d)) := by
    induction l with
    | nil => simp at e
    | cons d l ih =>
      change 1 ≤ bit (zero s d) + sumN l _
      obtain ⟨u,hu,he⟩ := e
      rcases List.mem_cons.mp hu with rfl | h
      · simp [bit,he]
      · exact Nat.le_trans (ih ⟨u,h,he⟩) (Nat.le_add_left _ _)
  have cover : sumN samples (fun s => bit (bad s)) ≤
      sumN samples (fun s => sumN ds (fun d => bit (zero s d))) := by
    clear size roots
    induction samples with
    | nil => exact Nat.le_refl _
    | cons s l ih =>
      apply Nat.add_le_add _ (ih (fun x hx => witness x (by simp [hx])))
      change bit (bad s) ≤ sumN ds (fun d => bit (zero s d))
      cases e : bad s with
      | false => exact Nat.zero_le _
      | true => exact pos s ds (witness s (by simp) e)
  rw [swapN] at cover
  have b := Nat.le_trans cover (capN ds _ _ roots)
  rw [size]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans b
    (Nat.mul_le_mul_right _ count))) (by decide)

-- Integer work accounting for one fresh independent uniform 15-bit gate.
-- No assumption that a concrete hash implements a random oracle is proved.
theorem work : (7181+2*L)*2^128 ≤ 2^15*q ∧ 7181 ≤ 2^13 ∧
    4*2^19 - 4*2^15 = 1966080 := by decide
#print axioms line
#print axioms separationBudget
#print axioms work
end Adaptive

/- Instantiation guide and limits (5x5 fixture only).

Fix the received word and all prior transcript choices BEFORE sampling.
For every possible x form the list of next-level coefficient vectors
agreeing on at least A+64 projected rows, where A = 57523 + 64*j.
These lists ignore the DEEP responses and the round polynomial. The
Johnson bound uses lane degree <6304 at every binary fold, since lanes
combine at a common row coordinate. The list size is at most 6233.

Take residuals mix(x,y,z,u,v)-w for triples from these lists with x≠y.
Discard zero residuals. The first DEEP map on the 8 remaining lanes is
sum_i z^i P_i(z^8), degree <65536 and injective as a polynomial by the
distinct residue classes. Later maps are ordinary novel-basis evaluation
on vectors of length 32768, 16384 and 8192. Linear independence follows
from distinct basis degrees. These facts would discharge the root bound
by six independent draws, including repeated points. separationBudget
does the union counting. No union over responses chosen after sampling.

After unbatching, choose one candidate per successful x. Its fingerprint
equals the affine interpolation of the two DEEP responses. Apply line.
The difference between dot(f(x),weights(x)) and the round claim has
degree at most two. Three distinct successes force equality, so adding
endpoint evaluations recovers the prior dot product. A row discrepancy
is vector-affine, hence two distinct roots force agreement at both
endpoints. These are the quadratic and unique premises of adaptive.
If prior agreement M ≤ A-1 then k successes satisfy
k*(A+64) ≤ n+(k-1)*M, so 65*k ≤ n-A+1 ≤ 466766.

Rust blob f810b8d723a61c4485fa5bc849f4202bd118a43a lines 1097-1229:
points precede responses, round coefficients precede fold nonce, and
batch weights follow a separate nonce. At a fixed x and transcript,
a candidate violating an unbatched equation passes a random linear
combination with probability 1/q, by conditioning on all weights except
one with nonzero discrepancy. Union over L candidates costs L/q.
Accounting for this separate gate, query transfer at the tree switch,
and adaptive random-oracle queries remains external. Rejecting zero
on fold one can only remove successes for an unconditioned draw.

-/

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {K I R : Type} [Field K] [IsCharP K 2]

def eval2 (a b c x : K) := a + x*(b+x*c)
def roundClaim (a t c x : K) := a + x*(t+(x+1)*c)

theorem three (a b c x y z : K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : eval2 a b c x = 0) (r : eval2 a b c y = 0) (s : eval2 a b c z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold eval2 at *
  have m : (x-y)*(b+(x+y)*c) = 0 := by grind
  have n : (x-z)*(b+(x+z)*c) = 0 := by grind
  have h : b+(x+y)*c = 0 := by grind
  have k : b+(x+z)*c = 0 := by grind
  have u : (y-z)*c = 0 := by grind
  grind

def dot (v w : I → K) : List I → K
  | [] => 0
  | i::is => v i * w i + dot v w is

def lin (u v : I → K) (x : K) (i : I) := u i + x*v i

theorem expand (u v w d : I → K) (is : List I) (x : K) :
    dot (lin u v x) (lin w d x) is =
    eval2 (dot u w is) (dot u d is + dot v w is) (dot v d is) x := by
  induction is with
  | nil => simp [dot,eval2]; grind
  | cons i is ih =>
    simp only [dot,ih,eval2]
    unfold lin
    grind

theorem endpoints (is : List I) (u v w d : I → K) (a t c : K)
    (xs : List K) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, dot (lin u v x) (lin w d x) is = roundClaim a t c x) :
    xs.length ≤ 2 ∨ dot (lin u v 0) (lin w d 0) is +
      dot (lin u v 1) (lin w d 1) is = t := by
  match xs with
  | [] | [_] | [_,_] => left; simp
  | x::y::z::rest =>
    right
    have eq (s : K) (hs : s ∈ x::y::z::rest) :
        eval2 (dot u w is-a) (dot u d is + dot v w is-t-c) (dot v d is-c) s = 0 := by
      have e := ok s hs
      rw [expand] at e
      unfold roundClaim eval2 at *
      grind
    simp only [List.nodup_cons,List.mem_cons,_root_.not_or] at nd
    obtain ⟨h,k,m⟩ := three _ _ _ x y z nd.1.1 nd.1.2.1 nd.2.1.1
      (eq x (by simp)) (eq y (by simp)) (eq z (by simp))
    rw [expand,expand]
    unfold eval2
    grind

def slope (x y : K) (u v : I → K) (i : I) := (v i-u i)*(y-x)⁻¹
def base (x y : K) (u v : I → K) (i : I) := u i-x*slope x y u v i
def join (x y z : K) (u v : I → K) := lin (base x y u v) (slope x y u v) z

theorem affine (x y z : K) (u v : I → K) (ne : x ≠ y) :
    join x y z (lin u v x) (lin u v y) = lin u v z := by
  have inv := Field.mul_inv_cancel (show y-x ≠ 0 by grind)
  funext i
  have e : slope x y (lin u v x) (lin u v y) i = v i := by
    unfold slope lin
    grind
  change base _ _ _ _ i + z * slope _ _ _ _ i = _
  unfold base
  rw [e]
  unfold lin
  grind

/-- Coordinates of a linear map. Includes the novel-basis DEEP map
and every coordinate of each interleaved code row. -/
def LinearMapOn {J : Type} (g : (I → K) → J → K) :=
  ∀ (u v : I → K) (s : K), g (lin u v s) = lin (g u) (g v) s

theorem comm {J : Type} (g : (I → K) → J → K) (h : LinearMapOn g)
    (x y z : K) (u v : I → K) (ne : x ≠ y) :
    g (join x y z u v) = join x y z (g u) (g v) := by
  have inv := Field.mul_inv_cancel (show y-x ≠ 0 by grind)
  have l : join x y x u v = u := by funext i; unfold join lin base; grind
  have r : join x y y u v = v := by funext i; unfold join lin base slope; grind
  have e (t : K) : g (join x y t u v) = lin (g (base x y u v)) (g (slope x y u v)) t := h _ _ _
  rw [e z,← affine x y z (g (base x y u v)) (g (slope x y u v)) ne,← e x,← e y,l,r]

theorem dotLinear {J : Type} (is : List I) (m : J → I → K) :
    LinearMapOn (fun u j => dot u (m j) is) := by
  intro u v s
  funext j
  change dot _ _ is = dot _ _ is + s * dot _ _ is
  induction is with
  | nil => simp [dot]; grind
  | cons i is ih =>
    simp only [dot,ih]
    unfold lin
    grind

variable {J : Type}
noncomputable def same (u v : J → K) : Bool := by
  classical
  exact decide (u = v)
omit [Field K] [IsCharP K 2] in
theorem eqSame (u v : J → K) : same u v = true ↔ u = v := by
  classical
  simp [same]

/-- One first-level fold. All matrices, received rows and weights are
fixed within a history. xs lists successful UNBATCHED challenges.
The separation premise is local to triples in the precomputed lists.
The inherited predicate below uses the actual two endpoint dot products. -/
theorem linearFold (is : List I) (rows : List R) (nr : rows.length = n)
    (enc : R → (I → K) → J → K) (linear : ∀ r, LinearMapOn (enc r)) (recv delta : R → J → K)
    (deep : Fin 6 → I → K) (responses diff : Fin 6 → K)
    (w d : I → K) (constant target square : K)
    (j : Nat) (hj : j < 4)
    (xs : List K) (nd : xs.Nodup) (cand : K → I → K)
    (allowed : K → (I → K) → Prop)
    (sep : ∀ x y z u v b, x ≠ y → allowed x u → allowed y v → allowed z b →
      (fun i => dot (join x y z u v) (deep i) is) = (fun i => dot b (deep i) is) →
      join x y z u v = b)
    (ok : ∀ z ∈ xs, allowed z (cand z) ∧
      (fun i => dot (cand z) (deep i) is) = lin responses diff z)
    (sc : ∀ z ∈ xs, dot (cand z) (lin w d z) is = roundClaim constant target square z)
    (cross : ∀ z ∈ xs, a+(j+1)*64 ≤ sumN rows (fun r =>
      bit (same (enc r (cand z)) (lin (recv r) (delta r) z)))) :
    xs.length ≤ 7181 ∨ ∃ f : K → I → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rows (fun r => bit
        (same (enc r (f 0)) (lin (recv r) (delta r) 0) &&
         same (enc r (f 1)) (lin (recv r) (delta r) 1))) := by
  let fp := fun u i => dot u (deep i) is
  let hit := fun z u r => same (enc r u) (lin (recv r) (delta r) z)
  have al := line xs cand allowed fp (lin responses diff) join join
    (comm fp (dotLinear is deep)) (fun x y z ne => affine x y z responses diff ne) sep ok
  apply adaptive xs nd cand join (fun x hx y hy => al x y hx hy) hit rows nr j hj cross
    (fun f => dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target)
    (fun f r => hit 0 (f 0) r && hit 1 (f 1) r)
  · intro x hx y hy ne align
    apply endpoints is (base x y (cand x) (cand y)) (slope x y (cand x) (cand y))
      w d constant target square xs nd
    intro z hz
    rw [← sc z hz, ← align z hz]
    rfl
  · intro x y u v ne r _ miss z t hz ht
    apply Classical.byContradiction
    intro nz
    let left := enc r (base x y u v)
    let right := enc r (slope x y u v)
    have e (s : K) : enc r (join x y s u v) = lin left right s :=
      linear r _ _ _
    have h (s : K) : hit s (join x y s u v) r = true ↔
        lin left right s = lin (recv r) (delta r) s := by
      unfold hit
      rw [eqSame,e]
    have all (s : K) : hit s (join x y s u v) r = true := by
      apply (h s).mpr
      rw [← affine z t s left right nz,(h z).mp hz,(h t).mp ht,affine z t s _ _ nz]
    simp [all] at miss

theorem fold (is : List I) (rows : List R) (nr : rows.length = n)
    (matrix : R → J → I → K) (recv delta : R → J → K)
    (deep : Fin 6 → I → K) (responses diff : Fin 6 → K)
    (w d : I → K) (constant target square : K)
    (j : Nat) (hj : j < 4)
    (xs : List K) (nd : xs.Nodup) (cand : K → I → K)
    (allowed : K → (I → K) → Prop)
    (sep : ∀ x y z u v b, x ≠ y → allowed x u → allowed y v → allowed z b →
      (fun i => dot (join x y z u v) (deep i) is) = (fun i => dot b (deep i) is) →
      join x y z u v = b)
    (ok : ∀ z ∈ xs, allowed z (cand z) ∧
      (fun i => dot (cand z) (deep i) is) = lin responses diff z)
    (sc : ∀ z ∈ xs, dot (cand z) (lin w d z) is = roundClaim constant target square z)
    (cross : ∀ z ∈ xs, a+(j+1)*64 ≤ sumN rows (fun r =>
      bit (same (fun i => dot (cand z) (matrix r i) is) (lin (recv r) (delta r) z)))) :
    xs.length ≤ 7181 ∨ ∃ f : K → I → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rows (fun r => bit
        (same (fun i => dot (f 0) (matrix r i) is) (lin (recv r) (delta r) 0) &&
         same (fun i => dot (f 1) (matrix r i) is) (lin (recv r) (delta r) 1))) := by
  exact linearFold is rows nr (fun r u i => dot u (matrix r i) is)
    (fun r => dotLinear is (matrix r)) recv delta deep responses diff w d constant target
    square j hj xs nd cand allowed sep ok sc cross
#print axioms fold

/-- One nonzero discrepancy coordinate after fixing the other six
weights. The coordinate may be selected separately for each candidate. -/
theorem batchFiber (values : List K) (nd : values.Nodup)
    (residual rest : K) (nz : residual ≠ 0) (accept : K → Bool)
    (check : ∀ x ∈ values, accept x = true → rest+x*residual = 0) :
    sumN values (fun x => bit (accept x)) ≤ 1 := by
  apply single values accept nd
  intro x hx y hy ax ay
  have u := check x hx ax
  have v := check y hy ay
  grind

/-- Aggregate over the six fixed coordinates in a candidate's own
coordinate ordering. Each has q choices. -/
theorem batchCandidate {B : Type} (others : List B) (sz : others.length = q^6)
    (values : List K) (nd : values.Nodup)
    (residual : K) (rest : B → K) (nz : residual ≠ 0) (accept : B → K → Bool)
    (check : ∀ b ∈ others, ∀ x ∈ values, accept b x = true → rest b+x*residual = 0) :
    sumN others (fun b => sumN values (fun x => bit (accept b x))) ≤ q^6 := by
  have h := capN others _ 1 (fun b hb => batchFiber values nd residual (rest b) nz
    (accept b) (check b hb))
  simpa [sz] using h

theorem batchUnion {C : Type} (cs : List C) (len : cs.length ≤ L)
    (mass : C → Nat) (one : ∀ c ∈ cs, mass c ≤ q^6)
    (bad : Nat) (cover : bad ≤ sumN cs mass) :
    q*bad ≤ 2^13*q^7 := by
  have e := Nat.le_trans cover (capN cs mass _ one)
  exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_trans e
    (Nat.mul_le_mul_right _ len))) (by decide)

/-- P_j is existence of a nearby candidate with the correct inherited
claim at agreement a+64*j. Each implication is used at its own prefix
after ruling out a DEEP exception, a fold exception and a batch error. -/
theorem chain (P : Nat → Prop) (step : ∀ j, j < 4 → P (j+1) → P j) :
    P 4 → P 0 := fun h => step 0 (by decide) (step 1 (by decide)
      (step 2 (by decide) (step 3 (by decide) h)))

/-- Trial model. The work variate and scalar are independent uniform
components of one fresh labelled trial. Only ONE out of 32768 work
values is accepted. Separate conservative allowance for the quadratic.
Four distinct rounds are charged against one total trial count. -/
theorem fold15 (k : Nat) (hk : k ≤ 7181) :
    (k+2*L)*q ≤ 2^15*q := by
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.add_le_add_right hk _) (by decide))

/-- Weighted finite histories. Each first-error count at a newly
exposed trial is bounded on the same full tape space. Does not assume
independent rounds. This requires the caller to establish the fresh
trial model for the hash transcript. -/
theorem trials {H : Type} (steps : List H) (pop : Nat) (eligible err : H → Nat)
    (localBound : ∀ h ∈ steps, q * err h ≤ eligible h)
    (T bad : Nat) (budget : sumN steps eligible ≤ T * pop)
    (first : bad ≤ sumN steps err) : q * bad ≤ T * pop := by
  have b : q * sumN steps err ≤ sumN steps eligible := by
    clear first budget
    induction steps with
    | nil => simp [sumN]
    | cons x l ih =>
      change q*(err x + sumN l err) ≤ eligible x + sumN l eligible
      rw [Nat.mul_add]
      exact Nat.add_le_add (localBound x (by simp)) (ih (fun z hz => localBound z (by simp [hz])))
  exact Nat.le_trans (Nat.mul_le_mul_left q first) (Nat.le_trans b budget)

theorem parameters :
    checks 64 8192 15 ∧ passes (a+4*64) 35 = true ∧
    passes (a+4*64) 34 = false ∧
    7181+2*L = 19647 ∧ 2^15-19647 = 13121 ∧
    4*2^15 = 131072 ∧ 16*(4*2^15) = 4*2^19 := by
  exact ⟨wide,roundedChecks.2.1,roundedChecks.2.2.1,by decide⟩

#print axioms batchCandidate
#print axioms batchUnion
#print axioms chain
#print axioms fold15
#print axioms trials
#print axioms parameters
end Fold15

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {K : Type} [Field K] [IsCharP K 2]

/-- Horner representation with degree at most d. -/
inductive Deg : Nat → (K → K) → Prop
  | const (a : K) : Deg 0 (fun _ => a)
  | next {d : Nat} {p : K → K} (a : K) (prev : Deg d p) :
      Deg (d+1) (fun t => a + t * p t)

theorem shift {p : K → K} {d : Nat} (h : Deg d p) (b c : K) :
    Deg d (fun t => b+c*p t) := by
  induction h generalizing b with
  | const a => exact .const _
  | @next d p a _ ih =>
    have e : (fun t => b+c*(a+t*p t)) =
        (fun t => (b+c*a)+t*(0+c*p t)) := by funext t; grind
    rw [e]
    exact .next _ (ih 0)

theorem quotient (d : Nat) (p : K → K) (h : Deg (d+1) p) (r : K) :
    ∃ g : K → K, Deg d g ∧ ∀ t, p t - p r = (t-r)*g t := by
  induction d generalizing p with
  | zero =>
    cases h with
    | next a hp =>
      cases hp with
      | const b => exact ⟨_,.const b,by intro t; grind⟩
  | succ d ih =>
    cases h with
    | @next _ f a hf =>
      obtain ⟨g,hg,e⟩ := ih f hf
      exact ⟨_,.next (f r) hg,by intro t; have eq := e t; grind⟩

theorem rootCount (d : Nat) (p : K → K) (h : Deg d p) (nz : ∃ t, p t ≠ 0)
    (roots : List K) (nd : roots.Nodup) (zero : ∀ t ∈ roots, p t = 0) :
    roots.length ≤ d := by
  induction d generalizing p roots with
  | zero =>
    cases h with
    | const b =>
      obtain ⟨t,ht⟩ := nz
      cases roots with
      | nil => simp
      | cons x xs => exact False.elim (ht (zero x (by simp)))
  | succ d ih =>
    cases roots with
    | nil => simp
    | cons x xs =>
      obtain ⟨g,hg,e⟩ := quotient d p h x
      have zx := zero x (by simp)
      obtain ⟨t,ht⟩ := nz
      have gt : g t ≠ 0 := by have et := e t; grind
      obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
      apply Nat.succ_le_succ
      apply ih g hg ⟨t,gt⟩ xs nd'
      intro y hy
      have ne : y ≠ x := by intro he; subst y; exact no hy
      have zy := zero y (by simp [hy])
      have ey := e y
      grind

/-- Independent samples WITH replacement. The one-point domain has
no repeats, but repeated coordinates in a sample tuple are retained. -/
def tuples (xs : List K) : Nat → List (List K)
  | 0 => [[]]
  | n+1 => xs.flatMap (fun x => (tuples xs n).map (fun t => x::t))

omit [Field K] [IsCharP K 2] in
theorem tupleSize (xs : List K) (m : Nat) :
    (tuples xs m).length = xs.length^m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    rw [tuples, Nat.pow_succ,Nat.mul_comm,← ih]
    generalize tuples xs m = ts
    clear ih
    induction xs with
    | nil => simp
    | cons x xs h =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
        Nat.add_mul,Nat.one_mul]
      omega

theorem six (p : K → K) (h : Deg 65535 p) (nz : ∃ t, p t ≠ 0)
    (domain : List K) (nd : domain.Nodup) (test : K → Bool)
    (yes : ∀ t, test t = true → p t = 0) :
    (tuples (domain.filter test) 6).length ≤ (2^16)^6 := by
  rw [tupleSize]
  have r := rootCount _ _ h nz _ (nd.filter test)
    (fun t ht => yes t (List.mem_filter.mp ht).2)
  exact Nat.pow_le_pow_left (Nat.le_trans r (by decide)) _
#print axioms six
end Fold15

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {K I R J : Type} [Field K] [IsCharP K 2]

/-- If the previous statement has no witness at the input threshold,
then the successful unbatched challenge set, even with the extra 2L
allowance, fits one fresh 15-bit work trial. -/
theorem noPrior15 (is : List I) (rows : List R) (nr : rows.length = n)
    (matrix : R → J → I → K) (recv delta : R → J → K)
    (deep : Fin 6 → I → K) (responses diff : Fin 6 → K)
    (w d : I → K) (constant target square : K)
    (j : Nat) (hj : j < 4)
    (xs : List K) (nd : xs.Nodup) (cand : K → I → K)
    (allowed : K → (I → K) → Prop)
    (sep : ∀ x y z u v b, x ≠ y → allowed x u → allowed y v → allowed z b →
      (fun i => dot (join x y z u v) (deep i) is) = (fun i => dot b (deep i) is) →
      join x y z u v = b)
    (ok : ∀ z ∈ xs, allowed z (cand z) ∧
      (fun i => dot (cand z) (deep i) is) = lin responses diff z)
    (sc : ∀ z ∈ xs, dot (cand z) (lin w d z) is = roundClaim constant target square z)
    (cross : ∀ z ∈ xs, a+(j+1)*64 ≤ sumN rows (fun r =>
      bit (same (fun i => dot (cand z) (matrix r i) is) (lin (recv r) (delta r) z))))
    (noPrior : ¬ ∃ f : K → I → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rows (fun r => bit
        (same (fun i => dot (f 0) (matrix r i) is) (lin (recv r) (delta r) 0) &&
         same (fun i => dot (f 1) (matrix r i) is) (lin (recv r) (delta r) 1)))) :
    xs.length ≤ 7181 ∧ (xs.length+2*L)*q ≤ 2^15*q := by
  have r := fold is rows nr matrix recv delta deep responses diff w d
    constant target square j hj xs nd cand allowed sep ok sc cross
  have k := r.resolve_right noPrior
  exact ⟨k,fold15 _ k⟩
#print axioms noPrior15
end Fold15

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {A B K I : Type}

theorem countFilter (xs : List A) (p : A → Bool) :
    sumN xs (fun x => bit (p x)) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [sumN,bit,h] at * <;> omega

theorem tupleFilter (xs : List A) (p : A → Bool) (m : Nat) :
    (tuples xs m).filter (fun s => s.all p) = tuples (xs.filter p) m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    rw [tuples,tuples,List.filter_flatMap,← ih]
    generalize tuples xs m = ts
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs h =>
      rw [List.flatMap_cons,h,List.filter_map]
      cases e : p x <;> simp [Function.comp_def,e,List.filter_eq_nil_iff]

theorem tupleLen (xs : List A) (m : Nat) (s : List A) (hs : s ∈ tuples xs m) :
    s.length = m := by
  induction m generalizing s with
  | zero => simp [tuples] at hs; simp [hs]
  | succ m ih =>
    rw [tuples,List.mem_flatMap] at hs
    obtain ⟨x,_,h⟩ := hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    simp [ih t ht]

def pairs (xs : List A) (ys : List B) := xs.flatMap fun x => ys.map fun y => (x,y)
theorem paired (xs : List A) (ys : List B) {x : A} {y : B} (hx : x ∈ xs) (hy : y ∈ ys) :
    (x,y) ∈ pairs xs ys := List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
theorem pairSize (xs : List A) (ys : List B) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

abbrev Entry (K I : Type) := K × (I → K)
abbrev Triple (K I : Type) := Entry K I × Entry K I × Entry K I
def entries (dom : List K) (cs : K → List (I → K)) :=
  dom.flatMap fun x => (cs x).map fun u => (x,u)
def triples (es : List (Entry K I)) := pairs es (pairs es es)
theorem tripleSize (dom : List K) (sz : dom.length = q) (cs : K → List (I → K))
    (cap : ∀ x, (cs x).length ≤ L) :
    (triples (entries dom cs)).length ≤ (q*L)^3 := by
  have b : (entries dom cs).length ≤ q*L := by
    rw [entries,List.length_flatMap,←sz]
    exact capN dom _ _ (fun x _ => by simpa using cap x)
  rw [triples,pairSize,pairSize,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul b b) b

variable [Field K] [IsCharP K 2]
def lhsVec (t : Triple K I) := join t.1.1 t.2.1.1 t.2.2.1 t.1.2 t.2.1.2
def residual (is : List I) (basis : K → I → K) (t : Triple K I) (s : K) :=
  dot (lhsVec t) (basis s) is - dot t.2.2.2 (basis s) is
noncomputable def collision (is : List I) (basis : K → I → K)
    (s : List K) (t : Triple K I) : Bool := by
  classical
  exact decide (lhsVec t ≠ t.2.2.2) && s.all (fun z => decide (residual is basis t z = 0))

theorem perTriple (is : List I) (basis : K → I → K) (dom : List K) (nd : dom.Nodup)
    (poly : ∀ u v : I → K, u ≠ v →
      Deg 65535 (fun z => dot u (basis z) is - dot v (basis z) is) ∧
      ∃ z, dot u (basis z) is - dot v (basis z) is ≠ 0)
    (t : Triple K I) :
    sumN (tuples dom 6) (fun s => bit (collision is basis s t)) ≤ (2^16)^6 := by
  classical
  rw [countFilter]
  by_cases e : lhsVec t = t.2.2.2
  · have nil : (tuples dom 6).filter (fun _ => false) = [] := by simp [List.eq_nil_iff_forall_not_mem]
    simp [collision,e,nil]
  obtain ⟨degree,nz⟩ := poly _ _ e
  let p := fun z => decide (residual is basis t z = 0)
  have h : (fun s => collision is basis s t) = (fun s : List K => s.all p) := by
    funext s
    simp [collision,e,p]
  rw [h,tupleFilter]
  exact six _ degree nz dom nd p (by simp [p,residual])

noncomputable def badDraw (is : List I) (basis : K → I → K)
    (dom : List K) (cs : K → List (I → K)) (s : List K) :=
  (triples (entries dom cs)).any (collision is basis s)

theorem deep250 (is : List I) (basis : K → I → K)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (cs : K → List (I → K)) (cap : ∀ x, (cs x).length ≤ L)
    (poly : ∀ u v : I → K, u ≠ v →
      Deg 65535 (fun z => dot u (basis z) is - dot v (basis z) is) ∧
      ∃ z, dot u (basis z) is - dot v (basis z) is ≠ 0) :
    sumN (tuples dom 6) (fun s => bit (badDraw is basis dom cs s)) * 2^250 ≤ q^6 := by
  have len : (tuples dom 6).length = q^6 := by rw [tupleSize,sz]
  exact Nat.le_trans (separationBudget _ _ len (tripleSize dom sz cs cap)
    (collision is basis) (badDraw is basis dom cs)
    (fun t _ => perTriple is basis dom nd poly t)
    (fun s _ h => List.any_eq_true.mp h)) (Nat.le_of_eq len)

def samples (basis : K → I → K) (s : List K) (len : s.length = 6) (i : Fin 6) :=
  basis (s.get ⟨i.val, by omega⟩)

theorem separate (is : List I) (basis : K → I → K)
    (dom : List K) (all : ∀ x, x ∈ dom) (cs : K → List (I → K))
    (s : List K) (len : s.length = 6) (good : badDraw is basis dom cs s = false)
    (x y z : K) (u v b : I → K) (_ : x ≠ y)
    (hu : u ∈ cs x) (hv : v ∈ cs y) (hb : b ∈ cs z)
    (eq : (fun i => dot (join x y z u v) (samples basis s len i) is) =
      (fun i => dot b (samples basis s len i) is)) : join x y z u v = b := by
  classical
  apply Classical.byContradiction
  intro ne
  let t : Triple K I := ((x,u),(y,v),(z,b))
  have mem (a : K) (p : I → K) (h : p ∈ cs a) : (a,p) ∈ entries dom cs :=
    List.mem_flatMap.mpr ⟨a,all a,List.mem_map.mpr ⟨p,h,rfl⟩⟩
  have mt : t ∈ triples (entries dom cs) :=
    paired _ _ (mem _ _ hu) (paired _ _ (mem _ _ hv) (mem _ _ hb))
  have c : collision is basis s t = true := by
    rw [collision,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨ne,?_⟩
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    have h := congrFun eq (⟨i.val,by omega⟩ : Fin 6)
    rw [decide_eq_true_eq]
    change dot (join x y z u v) (basis (s.get i)) is = dot b (basis (s.get i)) is at h
    change dot (join x y z u v) (basis (s.get i)) is - dot b (basis (s.get i)) is = 0
    rw [h]
    grind
  have ok : badDraw is basis dom cs s = true := List.any_eq_true.mpr ⟨t,mt,c⟩
  simp [good] at ok
#print axioms separate
#print axioms deep250

/-- Finite Johnson bound without real arithmetic. The tangent at 684
separates 6234 candidates by 43500 incidence units. -/
def twicePairs (m : Nat) := m*(m-1)
theorem tangent (m : Nat) : 1367*m ≤ 467856 + twicePairs m := by
  unfold twicePairs
  by_cases h : m = 0
  · simp [h]
  have eq : m*(m-1)+m=m*m := by
    rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  by_cases le : m ≤ 684
  · have b := Nat.mul_le_mul_right (684-m) le
    rw [Nat.mul_sub,Nat.mul_sub] at b
    have t := Nat.mul_le_mul_left m le
    have u := Nat.mul_le_mul_left 684 le
    omega
  · have b := Nat.mul_le_mul_right (m-684) (show 684 ≤ m by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at b
    have t := Nat.mul_le_mul_left m (show 684 ≤ m by omega)
    have u := Nat.mul_le_mul_left 684 (show 684 ≤ m by omega)
    omega

theorem scaleN (l : List A) (f : A → Nat) (c : Nat) :
    sumN l (fun a => c * f a) = c * sumN l f := by
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    simp only [sumN,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add]

theorem leN (l : List A) (f g : A → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumN l f ≤ sumN l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem nextPairs (m : Nat) : twicePairs (m+1) = twicePairs m + 2*m := by
  unfold twicePairs
  rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
  by_cases h : m=0
  · simp [h]
  have eq : m*(m-1)+m=m*m := by
    rw [←Nat.mul_succ,show (m-1).succ=m by omega]
  omega

def mult (cs : List A) (hit : A → B → Bool) (r : B) := sumN cs (fun c => bit (hit c r))

theorem overlapTotal (cs : List A) (rs : List B) (hit : A → B → Bool)
    (nd : cs.Nodup)
    (overlap : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d →
      sumN rs (fun r => bit (hit c r && hit d r)) ≤ 6303) :
    sumN rs (fun r => twicePairs (mult cs hit r)) ≤ twicePairs cs.length * 6303 := by
  induction cs with
  | nil => simpa [mult,twicePairs,sumN] using (capN rs (fun _ => 0) 0 (by simp))
  | cons c cs ih =>
    obtain ⟨nc,nd'⟩ := List.nodup_cons.mp nd
    have prev := ih nd' (fun u hu v hv => overlap u (by simp [hu]) v (by simp [hv]))
    let both := fun r d => bit (hit c r && hit d r)
    have h : sumN rs (fun r => sumN cs (both r)) ≤ cs.length * 6303 := by
      rw [swapN]
      apply capN
      intro d hd
      exact overlap c (by simp) d (by simp [hd]) (fun e => nc (e.symm ▸ hd))
    have e : (fun r => twicePairs (mult (c::cs) hit r)) =
        fun r => twicePairs (mult cs hit r) + 2 * sumN cs (both r) := by
      funext r
      change twicePairs (bit (hit c r) + mult cs hit r) = _
      cases eq : hit c r with
      | false =>
        have z := capN cs (both r) 0 (by simp [both,eq,bit])
        simp [bit] at *
        omega
      | true =>
        have m : sumN cs (both r) = mult cs hit r := by simp [both,eq,mult]
        rw [m,show bit true = 1 from rfl,Nat.add_comm,nextPairs]
    rw [e,addN,scaleN,List.length_cons,nextPairs]
    omega

theorem johnson (cs : List A) (rs : List B) (nr : rs.length = n)
    (hit : A → B → Bool) (nd : cs.Nodup)
    (near : ∀ c ∈ cs, a ≤ sumN rs (fun r => bit (hit c r)))
    (overlap : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d →
      sumN rs (fun r => bit (hit c r && hit d r)) ≤ 6303) : cs.length ≤ L := by
  apply Nat.le_of_not_gt
  intro big
  let ds := cs.take 6234
  have len : ds.length = 6234 := by
    unfold L at big
    simp [ds,Nat.min_eq_left (show 6234 ≤ cs.length by omega)]
  have sub : ds ⊆ cs := List.take_subset _ _
  have b := overlapTotal ds rs hit (nd.take)
    (fun c hc d hd => overlap c (sub hc) d (sub hd))
  have lower := floorN ds (fun c => sumN rs (fun r => bit (hit c r))) a
    (fun c hc => near c (sub hc))
  rw [swapN,len] at lower
  change 6234*a ≤ sumN rs (mult ds hit) at lower
  have t := leN rs (fun r => 1367 * mult ds hit r)
    (fun r => 467856 + twicePairs (mult ds hit r)) (fun r _ => tangent _)
  rw [scaleN,addN] at t
  have c := capN rs (fun _ => 467856) 467856 (by simp)
  rw [nr] at c
  rw [len] at b
  unfold n at c
  unfold a at lower
  rw [show twicePairs 6234 = 38856522 by decide] at b
  omega
#print axioms johnson

/-- A distinct pair differs in one lane. Their agreement with the
same received row implies a zero of that lane difference. -/
theorem laneList (cs : List A) (rs : List K) (nr : rs.length = n)
    (nd : rs.Nodup) (hit : A → K → Bool) (distinct : cs.Nodup)
    (near : ∀ c ∈ cs, a ≤ sumN rs (fun r => bit (hit c r)))
    (lane : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∃ p : K → K,
      Deg 6303 p ∧ (∃ z, p z ≠ 0) ∧ ∀ r ∈ rs, hit c r = true → hit d r = true → p r = 0) :
    cs.length ≤ L := by
  apply johnson cs rs nr hit distinct near
  intro c hc d hd ne
  obtain ⟨p,degree,nz,zero⟩ := lane c hc d hd ne
  rw [countFilter]
  apply rootCount _ p degree nz _ (nd.filter _)
  intro r hr
  obtain ⟨mem,both⟩ := List.mem_filter.mp hr
  rw [Bool.and_eq_true] at both
  obtain ⟨x,y⟩ := both
  exact zero r mem x y
#print axioms laneList

theorem uniformSeparation (is : List I) (basis : K → I → K)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (cs : K → List (I → K)) (rs : List K) (nr : rs.length = n) (dr : rs.Nodup)
    (hit : K → (I → K) → K → Bool) (distinct : ∀ x, (cs x).Nodup)
    (near : ∀ x, ∀ c ∈ cs x, a ≤ sumN rs (fun r => bit (hit x c r)))
    (lane : ∀ x, ∀ c ∈ cs x, ∀ d ∈ cs x, c ≠ d → ∃ p : K → K,
      Deg 6303 p ∧ (∃ z, p z ≠ 0) ∧
      ∀ r ∈ rs, hit x c r = true → hit x d r = true → p r = 0)
    (poly : ∀ u v : I → K, u ≠ v →
      Deg 65535 (fun z => dot u (basis z) is - dot v (basis z) is) ∧
      ∃ z, dot u (basis z) is - dot v (basis z) is ≠ 0) :
    (∀ x, (cs x).length ≤ L) ∧
    sumN (tuples dom 6) (fun s => bit (badDraw is basis dom cs s)) * 2^250 ≤ q^6 ∧
    ∀ s ∈ tuples dom 6, badDraw is basis dom cs s = false → ∃ len : s.length = 6,
      ∀ x y z u v b, x ≠ y → u ∈ cs x → v ∈ cs y → b ∈ cs z →
       (fun i => dot (join x y z u v) (samples basis s len i) is) =
       (fun i => dot b (samples basis s len i) is) → join x y z u v = b := by
  have cap := fun x => laneList (cs x) rs nr dr (hit x) (distinct x) (near x) (lane x)
  refine ⟨cap,deep250 is basis dom nd sz cs cap poly,?_⟩
  intro s hs h
  exact ⟨tupleLen _ _ _ hs, separate is basis dom all cs s _ h⟩
#print axioms uniformSeparation
end Fold15

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {K : Type} [Field K] [IsCharP K 2]

/-- Exact degree by a Horner representation with nonzero last coefficient. -/
inductive Lead : Nat → (K → K) → Prop
  | const (c : K) (nz : c ≠ 0) : Lead 0 (fun _ => c)
  | next {n : Nat} {p : K → K} (c : K) (h : Lead n p) :
      Lead (n+1) (fun z => c + z*p z)

theorem degPad {n : Nat} {p : K → K} (h : Deg n p) : Deg (n+1) p := by
  induction h with
  | const c =>
    have e : (fun _ : K => c) = (fun z => c + z * 0) := by funext z; grind
    rw [e]
    exact .next c (.const 0)
  | next c _ ih => exact .next c ih

theorem widen {n m : Nat} {p : K → K} (h : Deg n p) (le : n ≤ m) : Deg m p := by
  induction le with
  | refl => exact h
  | step _ ih => exact degPad ih

omit [IsCharP K 2] in
theorem degree {n : Nat} {p : K → K} (h : Lead n p) : Deg n p := by
  induction h with
  | const c _ => exact .const c
  | next c _ ih => exact .next c ih

theorem degAdd {n : Nat} {p r : K → K} (h : Deg n p) (k : Deg n r) :
    Deg n (fun z => p z + r z) := by
  induction h generalizing r with
  | const c => cases k; exact .const _
  | @next n p c _ ih =>
    cases k with
    | @next _ r b kr =>
      have e : (fun z => c + z*p z + (b+z*r z)) = (fun z => c+b+z*(p z+r z)) := by
        funext z; grind
      rw [e]
      exact .next _ (ih kr)

theorem leadAdd {n m : Nat} {p r : K → K} (h : Lead n p) (k : Deg m r) (lt : m < n) :
    Lead n (fun z => p z + r z) := by
  induction h generalizing m r with
  | const c _ => omega
  | @next n p c hp ih =>
    cases k with
    | const b =>
      have e : (fun z => c + z*p z + b) = (fun z => c+b+z*p z) := by funext z; grind
      rw [e]
      exact .next _ hp
    | @next m r b kr =>
      have e : (fun z => c + z*p z + (b+z*r z)) = (fun z => c+b+z*(p z+r z)) := by
        funext z; grind
      rw [e]
      exact .next _ (ih kr (by omega))

theorem leadScale {n : Nat} {p : K → K} (h : Lead n p) (s : K) (ns : s ≠ 0) :
    Lead n (fun z => s*p z) := by
  induction h with
  | const c nz => exact .const _ (by grind)
  | @next n p c hp ih =>
    have e : (fun z => s*(c+z*p z)) = (fun z => s*c+z*(s*p z)) := by funext z; grind
    rw [e]
    exact .next _ ih

theorem leadMul {n m : Nat} {p r : K → K} (h : Lead n p) (k : Lead m r) :
    Lead (n+m) (fun z => p z * r z) := by
  induction h with
  | const c nz => rw [Nat.zero_add]; exact leadScale k c nz
  | @next n p c hp ih =>
    have e : (fun z => (c+z*p z)*r z) = (fun z => (0+z*(p z*r z))+(0+c*r z)) := by
      funext z; grind
    rw [e,Nat.succ_add]
    exact leadAdd (.next 0 ih) (shift (degree k) 0 c) (by omega)

theorem leadQuot (d : Nat) (p : K → K) (h : Lead (d+1) p) (r : K) :
    ∃ g : K → K, Lead d g ∧ ∀ t, p t - p r = (t-r)*g t := by
  induction d generalizing p with
  | zero =>
    cases h with
    | next a hp =>
      cases hp with
      | const b nz => exact ⟨_,.const b nz,by intro t; grind⟩
  | succ d ih =>
    cases h with
    | @next _ f a hf =>
      obtain ⟨g,hg,e⟩ := ih f hf
      exact ⟨_,.next (f r) hg,by intro t; have eq := e t; grind⟩

theorem leadRoots (d : Nat) (p : K → K) (h : Lead d p)
    (roots : List K) (nd : roots.Nodup) (zero : ∀ t ∈ roots, p t = 0) :
    roots.length ≤ d := by
  induction d generalizing p roots with
  | zero =>
    cases h with
    | const b nz =>
      cases roots with
      | nil => simp
      | cons x xs => exact False.elim (nz (zero x (by simp)))
  | succ d ih =>
    cases roots with
    | nil => simp
    | cons x xs =>
      obtain ⟨g,hg,e⟩ := leadQuot d p h x
      have zx := zero x (by simp)
      obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
      apply Nat.succ_le_succ
      apply ih g hg
      · exact nd'
      intro y hy
      have ne : y ≠ x := by intro he; subst y; exact no hy
      have zy := zero y (by simp [hy])
      have ey := e y
      grind

/-- Scalar product of normalized factors. Read index bits low to high.
The value update is the scalar recurrence in NovelBasis::scaled_at.
The normalization constants must be nonzero. -/
def novel : List K → Nat → K → K
  | [], _, _ => 1
  | c::cs, j, z =>
    let tail := novel cs (j/2) (z*(z+c))
    if j%2 = 0 then tail else (z*c⁻¹)*tail

def powers : Nat → K → K
  | 0, _ => 1
  | n+1,z => z*powers n z

theorem varLead : Lead 1 (fun z : K => z) := by
  have e : (fun z : K => z) = fun z => 0+z*1 := by funext z; grind
  rw [e]
  exact .next _ (.const _ (by grind))

theorem powerLead (n : Nat) : Lead n (powers (K:=K) n) := by
  induction n with
  | zero => exact .const 1 (by grind)
  | succ n ih =>
    have h := leadMul varLead ih
    rw [Nat.add_comm] at h
    exact h

theorem novelLead (cs : List K) (nz : ∀ c ∈ cs, c ≠ 0)
    (j : Nat) (range : j < 2^cs.length) (f : K → K) (m : Nat)
    (hf : Lead m f) (pos : 0 < m) :
    Lead (j*m) (fun z => novel cs j (f z)) := by
  induction cs generalizing j m f with
  | nil =>
    simp at range
    rw [show j = 0 by omega,Nat.zero_mul]
    exact .const 1 (by grind)
  | cons c cs ih =>
    have nc := nz c (by simp)
    have inv := Field.mul_inv_cancel nc
    have sub := leadMul hf (leadAdd hf (.const c) pos)
    simp only [List.length_cons,Nat.pow_succ] at range
    have tail := ih (fun t ht => nz t (by simp [ht])) (j/2) (by omega) _ _ sub (by omega)
    have e : j*m = (j/2)*(m+m)+(j%2)*m := by
      rw [Nat.mul_add,←Nat.add_mul,←Nat.add_mul,show j/2+j/2+j%2=j by omega]
    rw [e]
    by_cases even : j%2 = 0
    · simp only [novel,even,if_true,Nat.zero_mul,Nat.add_zero]
      exact tail
    · have odd : j%2 = 1 := by omega
      rw [odd,Nat.one_mul,Nat.add_comm]
      simp only [novel,odd]
      exact leadMul (leadMul hf (.const c⁻¹ (by grind)) : Lead (m+0) _) tail

/-- lanes=8 on fold one. lanes=1 on later folds and on each RS lane. -/
def rowBasis (cs : List K) (lanes : Nat) (z : K) (i : Nat) :=
  powers (i%lanes) z * novel cs (i/lanes) (powers lanes z)

theorem rowLead (cs : List K) (nz : ∀ c ∈ cs, c ≠ 0)
    (lanes : Nat) (pos : 0 < lanes) (i : Nat) (hi : i/lanes < 2^cs.length) :
    Lead i (fun z => rowBasis cs lanes z i) := by
  have h := leadMul (powerLead (K:=K) (i%lanes))
    (novelLead cs nz _ hi _ _ (powerLead lanes) pos)
  rw [Nat.mul_comm (i/lanes) lanes,Nat.mod_add_div] at h
  exact h

/-- A difference of two coefficient vectors is either zero on the
index list or has exact degree equal to a differing index. -/
theorem dotLead (basis : K → Nat → K) (is : List Nat)
    (ord : is.Pairwise (· < ·)) (precise : ∀ i ∈ is, Lead i (fun z => basis z i))
    (u v : Nat → K) :
    (∀ i ∈ is, u i = v i) ∨
    ∃ m ∈ is, Lead m (fun z => dot u (basis z) is - dot v (basis z) is) := by
  induction is with
  | nil => left; simp
  | cons i is ih =>
    obtain ⟨smaller,order⟩ := List.pairwise_cons.mp ord
    have l := precise i (by simp)
    rcases ih order (fun j hj => precise j (by simp [hj])) with e|⟨m,hm,h⟩
    · by_cases eq : u i = v i
      · left; simpa using And.intro eq e
      have t (z : K) : dot u (basis z) is = dot v (basis z) is := by
        clear ih smaller order precise ord
        induction is with
        | nil => rfl
        | cons j js step =>
          rw [dot,dot,e j (by simp),step (fun k hk => e k (by simp [hk]))]
      refine .inr ⟨i,by simp,?_⟩
      have a := leadScale l (u i-v i) (by grind)
      have ident : (fun z => dot u (basis z) (i::is) - dot v (basis z) (i::is)) =
          (fun z => (u i-v i)*basis z i) := by
        funext z; rw [dot,dot,t z]; grind
      rw [ident]
      exact a
    · refine .inr ⟨m,by simp [hm],?_⟩
      have a := leadAdd h (shift (degree l) 0 (u i-v i)) (smaller m hm)
      have eq : (fun z => dot u (basis z) (i::is) - dot v (basis z) (i::is)) =
          (fun z => (dot u (basis z) is - dot v (basis z) is)+(0+(u i-v i)*basis z i)) := by
        funext z; rw [dot,dot]; grind
      rw [eq]
      exact a

def scalar (N : Nat) (cs : List K) (lanes : Nat) (z : K) (i : Fin N) :=
  rowBasis cs lanes z i.val
omit [IsCharP K 2] in
theorem finDot (N : Nat) (cs : List K) (lanes : Nat) (v : Fin N → K)
    (z : K) (is : List (Fin N)) :
    dot v (scalar N cs lanes z) is =
    dot (fun i => if h : i < N then v ⟨i,h⟩ else 0) (rowBasis cs lanes z) (is.map Fin.val) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [dot,ih,scalar]

theorem scalarPoly (N lanes D : Nat) (cs : List K) (nz : ∀ c ∈ cs, c ≠ 0)
    (pos : 0 < lanes) (fits : ∀ i < N, i/lanes < 2^cs.length)
    (max : N ≤ D+1) (big : D < q) (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (u v : Fin N → K) (ne : u ≠ v) :
    Deg D (fun z => dot u (scalar N cs lanes z) (List.finRange N) -
      dot v (scalar N cs lanes z) (List.finRange N)) ∧
    ∃ z, dot u (scalar N cs lanes z) (List.finRange N) -
      dot v (scalar N cs lanes z) (List.finRange N) ≠ 0 := by
  have mapped : (List.finRange N).map Fin.val = List.range N := by
    apply List.ext_getElem (by simp)
    intros; simp
  simp only [finDot,mapped]
  have pr : ∀ i ∈ List.range N, Lead i (fun z => rowBasis cs lanes z i) :=
    fun i hi => rowLead cs nz lanes pos i (fits i (List.mem_range.mp hi))
  rcases dotLead _ _ (List.pairwise_lt_range) pr
      (fun i => if h : i < N then u ⟨i,h⟩ else 0)
      (fun i => if h : i < N then v ⟨i,h⟩ else 0) with e|⟨m,hm,h⟩
  · exfalso
    apply ne
    funext i
    simpa using e i.val (List.mem_range.mpr i.isLt)
  · have lt := List.mem_range.mp hm
    refine ⟨widen (degree h) (by omega),?_⟩
    apply Classical.byContradiction
    intro none
    have b := leadRoots m _ h dom nd (by
      intro x _
      exact Classical.byContradiction (fun nn => none ⟨x,nn⟩))
    omega
#print axioms scalarPoly

/-- Each lane has 6304 active coefficients. N is the occupied prefix
after the binary fold. Unused words in the full buffer are zeros. -/
def laneVec (N W : Nat) (v : Fin N → K) (l : Fin W) (i : Fin 6304) : K :=
  if h : i.val*W+l.val < N then v ⟨_,h⟩ else 0

def encoded (N W : Nat) (cs : List K) (v : Fin N → K) (r : K) (l : Fin W) :=
  dot (laneVec N W v l) (scalar 6304 cs 1 r) (List.finRange 6304)

omit [IsCharP K 2] in
theorem laneDiff (N W : Nat) (size : N = 6304*W) (pos : 0 < W)
    (u v : Fin N → K) (ne : u ≠ v) :
    ∃ l : Fin W, laneVec N W u l ≠ laneVec N W v l := by
  apply Classical.byContradiction
  intro none
  apply ne
  funext i
  let l : Fin W := ⟨i.val % W, Nat.mod_lt _ pos⟩
  let j : Fin 6304 := ⟨i.val/W, (Nat.div_lt_iff_lt_mul pos).mpr (by rw [←size]; exact i.isLt)⟩
  have e : j.val * W + l.val = i.val := by
    change i.val/W * W + i.val%W = i.val
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have he : laneVec N W u l = laneVec N W v l :=
    Classical.byContradiction fun h => none ⟨l,h⟩
  have equal := congrFun he j
  simpa [laneVec,e] using equal

theorem laneWitness (N W : Nat) (size : N = 6304*W) (pos : 0 < W)
    (cs : List K) (nz : ∀ c ∈ cs, c ≠ 0) (depth : cs.length = 13)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (received : K → Fin W → K) (u v : Fin N → K) (ne : u ≠ v) :
    ∃ p : K → K, Deg 6303 p ∧ (∃ z, p z ≠ 0) ∧ ∀ r,
      encoded N W cs u r = received r → encoded N W cs v r = received r → p r = 0 := by
  obtain ⟨l,diff⟩ := laneDiff N W size pos u v ne
  obtain ⟨degree,nzEval⟩ := scalarPoly 6304 1 6303 cs nz (by decide)
    (by rw [depth]; intro i hi; rw [Nat.div_one]; omega) (by decide) (by decide)
    dom nd sz _ _ diff
  refine ⟨fun r => encoded N W cs u r l - encoded N W cs v r l,degree,nzEval,?_⟩
  intro r hu hv
  dsimp only
  rw [hu,hv]
  grind

/-- N, row width, DEEP lane count and DEEP outer log for each fold. -/
def geometry5 (N W lanes depth : Nat) : Prop :=
  (N=50432 ∧ W=8 ∧ lanes=8 ∧ depth=13) ∨
  (N=25216 ∧ W=4 ∧ lanes=1 ∧ depth=15) ∨
  (N=12608 ∧ W=2 ∧ lanes=1 ∧ depth=14) ∨
  (N=6304 ∧ W=1 ∧ lanes=1 ∧ depth=13)

theorem geometryFacts {N W lanes depth : Nat} (h : geometry5 N W lanes depth) :
    N = 6304*W ∧ 0 < W ∧ 0 < lanes ∧ N ≤ 65535+1 ∧ ∀ i < N, i/lanes < 2^depth := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> refine ⟨by decide, by decide, by decide, by decide, ?_⟩ <;> intro i hi <;> omega

noncomputable def nearRow (N W : Nat) (norms : List K) (received : K → K → Fin W → K)
    (x : K) (c : Fin N → K) (r : K) := same (encoded N W norms c r) (received x r)

theorem scalarSeparation (N W lanes : Nat) (code deep : List K)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (cs : K → List (Fin N → K)) (rs : List K) (nr : rs.length = n) (dr : rs.Nodup)
    (received : K → K → Fin W → K) (distinct : ∀ x, (cs x).Nodup)
    (near : ∀ x, ∀ c ∈ cs x, a ≤ sumN rs (fun r => bit (nearRow N W code received x c r))) :
    (∀ x, (cs x).length ≤ L) ∧
    sumN (tuples dom 6) (fun s => bit (badDraw (List.finRange N)
      (scalar N deep lanes) dom cs s)) * 2^250 ≤ q^6 := by
  obtain ⟨size,pos,lp,max,fits⟩ := geometryFacts geometry
  have pr := scalarPoly N lanes 65535 deep np lp fits max (by decide) dom nd sz
  have h := uniformSeparation (List.finRange N) _ dom nd sz all cs rs nr dr
    (nearRow N W code received) distinct near (by
      intro x u _ v _ ne
      obtain ⟨p,d,b,zero⟩ := laneWitness N W size pos code nc depth dom nd sz (received x) u v ne
      exact ⟨p,d,b,fun r _ hu hv => zero r ((eqSame _ _).mp hu) ((eqSame _ _).mp hv)⟩) pr
  exact ⟨h.1,h.2.1⟩
#print axioms scalarSeparation

theorem encodedLinear (N W : Nat) (code : List K) (r : K) :
    LinearMapOn (fun u => encoded N W code u r) := by
  intro u v s
  funext l
  have e : laneVec N W (lin u v s) l = lin (laneVec N W u l) (laneVec N W v l) s := by
    funext i
    unfold laneVec lin
    split <;> grind
  change dot (laneVec N W (lin u v s) l) _ _ = _
  rw [e]
  exact congrFun (dotLinear (List.finRange 6304) (fun _ : Unit => scalar 6304 code 1 r)
    (laneVec N W u l) (laneVec N W v l) s) ()

/-- Fix all pre-DEEP inputs. Filter the message universe before any
samples. The bad set is fixed before the responses, polynomial, nonce,
or adaptive choice of candidate. Every other sample block supports
the conditional 15-bit estimate uniformly in all such choices. -/
theorem scalarFold15 (N W lanes : Nat) (code deep : List K)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (messages : List (Fin N → K)) (uniq : messages.Nodup) (full : ∀ u, u ∈ messages)
    (rs : List K) (nr : rs.length = n) (dr : rs.Nodup)
    (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K)
    (j : Nat) (hj : j < 4) :
    let is := List.finRange N
    let hit := nearRow N W code (fun x r => lin (recv r) (delta r) x)
    ∃ bad : List K → Bool, sumN (tuples dom 6) (fun s => bit (bad s)) * 2^250 ≤ q^6 ∧
    ∀ s ∈ tuples dom 6, bad s = false → ∃ len : s.length = 6,
    ∀ (responses diff : Fin 6 → K) (constant square : K)
      (xs : List K) (_ : xs.Nodup) (cand : K → Fin N → K),
    (∀ z ∈ xs, (fun i => dot (cand z) (samples (scalar N deep lanes) s len i) is) =
      lin responses diff z) →
    (∀ z ∈ xs, dot (cand z) (lin w d z) is = roundClaim constant target square z) →
    (∀ z ∈ xs, a+(j+1)*64 ≤ sumN rs (fun r => bit (hit z (cand z) r))) →
    (¬ ∃ f : K → Fin N → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rs (fun r => bit (hit 0 (f 0) r && hit 1 (f 1) r))) →
    xs.length ≤ 7181 ∧ (xs.length+2*L)*q ≤ 2^15*q := by
  intro is hit
  let cs := fun x => messages.filter (fun u => decide (a ≤ sumN rs (fun r => bit (hit x u r))))
  have near : ∀ x, ∀ u ∈ cs x, a ≤ sumN rs (fun r => bit (hit x u r)) :=
    fun _ _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
  have sep := scalarSeparation N W lanes code deep geometry nc depth np dom nd sz all cs
    rs nr dr (fun x r => lin (recv r) (delta r) x) (fun x => uniq.filter _) near
  refine ⟨badDraw is (scalar N deep lanes) dom cs,sep.2,?_⟩
  intro s hs good
  have len := tupleLen _ _ _ hs
  refine ⟨len,?_⟩
  intro responses diff constant square xs nodup cand eval sc cross noPrior
  have ok (z : K) (hz : z ∈ xs) : cand z ∈ cs z := by
    apply List.mem_filter.mpr
    exact ⟨full _,decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) (cross z hz))⟩
  have r := linearFold is rs nr (fun r u => encoded N W code u r) (encodedLinear N W code)
    recv delta (samples (scalar N deep lanes) s len) responses diff w d constant target
    square j hj xs nodup cand (fun x u => u ∈ cs x)
    (separate is _ dom all cs s len good) (fun z hz => ⟨ok z hz,eval z hz⟩) sc cross
  have k := r.resolve_right noPrior
  exact ⟨k,fold15 _ k⟩
#print axioms scalarFold15
end Fold15

namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {K A B : Type} [Field K] [IsCharP K 2]

theorem flatSum (xs : List A) (f : A → List B) (g : B → Nat) :
    sumN (xs.flatMap f) g = sumN xs (fun x => sumN (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumN] at *; exact ih

def inner : List K → List K → K
  | u::us, v::vs => u*v + inner us vs
  | _, _ => 0

noncomputable def cancels (d g : List K) : Bool := by
  classical
  exact decide (inner d g = 0)

theorem batchCount (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (ds : List K) (nz : ∃ a ∈ ds, a ≠ 0) :
    sumN (tuples dom ds.length) (fun g => bit (cancels ds g)) ≤ q^(ds.length-1) := by
  classical
  induction ds with
  | nil => simp at nz
  | cons d ds ih =>
    let f := fun x t => bit (cancels (d::ds) (x::t))
    have e : sumN (tuples dom (d::ds).length) (fun g => bit (cancels (d::ds) g)) =
        sumN dom (fun x => sumN (tuples dom ds.length) (f x)) := by
      rw [List.length_cons,tuples,flatSum]
      simp [sumN,List.map_map,Function.comp_def,f]
    rw [e,List.length_cons,Nat.add_sub_cancel]
    by_cases z : d = 0
    · subst d
      obtain ⟨a,ha,hne⟩ := nz
      have mem : a ∈ ds := (List.mem_cons.mp ha).resolve_left hne
      have r := ih ⟨a,mem,hne⟩
      have b := capN dom (fun x => sumN (tuples dom ds.length) (f x))
        (q^(ds.length-1)) (by
          intro x _
          have ident : f x = fun t => bit (cancels ds t) := by
            funext t
            unfold f cancels
            rw [inner,show (0:K)*x + inner ds t = inner ds t by grind]
          change sumN _ (f x) ≤ _
          rw [ident]
          exact r)
      have pos := List.length_pos_of_mem mem
      rw [sz,Nat.mul_comm,← Nat.pow_succ,show (ds.length-1).succ=ds.length by omega] at b
      exact b
    · rw [swapN]
      have b := capN (tuples dom ds.length) (fun t => sumN dom (fun x => f x t)) 1
        (by
          intro t _
          apply batchFiber dom nd d (inner ds t) z (fun x => cancels (d::ds) (x::t))
          intro x _ h
          have he : inner (d::ds) (x::t) = 0 := of_decide_eq_true h
          rw [inner] at he
          grind)
      simpa [tupleSize,sz] using b
#print axioms batchCount

/-- For each inconsistent candidate record the seven residuals in
transcript order. Repetitions across candidates are harmless. -/
theorem batchAll (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (ds : List (List K)) (cap : ds.length ≤ L)
    (bad : ∀ d ∈ ds, d.length = 7 ∧ ∃ x ∈ d, x ≠ 0) :
    q * sumN (tuples dom 7) (fun g => bit (ds.any (fun d => cancels d g))) ≤ 2^13*q^7 := by
  have union (gs : List (List K)) :
      sumN gs (fun g => bit (ds.any (fun d => cancels d g))) ≤
      sumN ds (fun d => sumN gs (fun g => bit (cancels d g))) := by
    rw [swapN]
    induction gs with
    | nil => exact Nat.le_refl _
    | cons g gs ih =>
      apply Nat.add_le_add _ ih
      change bit (ds.any (fun d => cancels d g)) ≤ sumN ds _
      clear bad cap ih
      induction ds with
      | nil => exact Nat.le_refl _
      | cons d ds ih =>
        change _ ≤ bit (cancels d g) + sumN ds _
        cases e : cancels d g <;> simp [bit,e] at * <;> omega
  apply batchUnion ds cap _ _ _ (union _)
  intro d hd
  obtain ⟨len,nz⟩ := bad d hd
  have b := batchCount dom nd sz d nz
  rw [len] at b
  exact b
#print axioms batchAll
end Fold15
namespace Fold15
open Lean.Grind Adaptive AgreementLoss
variable {I K : Type} [Field K] [IsCharP K 2]
abbrev Equation (I K : Type) := (I → K) × K

def combine : List (Equation I K) → List K → Equation I K
  | e::es,g::gs =>
    let rest := combine es gs
    (lin rest.1 e.1 g, rest.2 + g*e.2)
  | _,_ => (fun _ => 0,0)

def discrepancy (is : List I) (u : I → K) (e : Equation I K) :=
  dot u e.1 is - e.2

theorem dotRight (u v w : I → K) (s : K) (is : List I) :
    dot u (lin v w s) is = dot u v is + s*dot u w is := by
  induction is with
  | nil => simp [dot]; grind
  | cons i is ih =>
    simp only [dot,ih]
    unfold lin
    grind

theorem combineEq (is : List I) (u : I → K) (es : List (Equation I K)) (gs : List K) :
    discrepancy is u (combine es gs) = inner (es.map (discrepancy is u)) gs := by
  have zero : dot u (fun _ => 0) is = 0 := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [dot,ih]; grind
  induction es generalizing gs with
  | nil => cases gs <;> simp [combine,inner,discrepancy,zero] <;> grind
  | cons e es ih =>
    cases gs with
    | nil => simp [combine,inner,discrepancy,zero]; grind
    | cons g gs =>
      have eq := ih gs
      simp only [List.map_cons,inner,combine,discrepancy,dotRight] at eq ⊢
      grind

noncomputable def faulty (is : List I) (es : List (Equation I K)) (u : I → K) : Bool := by
  classical
  exact decide (∃ e ∈ es, discrepancy is u e ≠ 0)

noncomputable def batchBad (is : List I) (es : List (Equation I K))
    (cs : List (I → K)) (gs : List K) :=
  ((cs.filter (faulty is es)).map (fun u => es.map (discrepancy is u))).any
    (fun d => cancels d gs)

theorem batchBudget (is : List I) (es : List (Equation I K)) (len : es.length = 7)
    (cs : List (I → K)) (cap : cs.length ≤ L)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) :
    q * sumN (tuples dom 7) (fun gs => bit (batchBad is es cs gs)) ≤ 2^13*q^7 := by
  classical
  unfold batchBad
  apply batchAll dom nd sz
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) cap
  intro d hd
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  have h := (List.mem_filter.mp hu).2
  unfold faulty at h
  obtain ⟨e,he,nz⟩ := _root_.of_decide_eq_true h
  exact ⟨by rw [List.length_map,len],_,List.mem_map.mpr ⟨e,he,rfl⟩,nz⟩

theorem unbatch (is : List I) (es : List (Equation I K)) (cs : List (I → K))
    (gs : List K) (good : batchBad is es cs gs = false)
    (u : I → K) (mem : u ∈ cs) (ok : dot u (combine es gs).1 is = (combine es gs).2) :
    ∀ e ∈ es, dot u e.1 is = e.2 := by
  classical
  intro e he
  apply Classical.byContradiction
  intro ne
  have err : faulty is es u = true := by
    unfold faulty
    apply _root_.decide_eq_true
    exact ⟨e,he,by unfold discrepancy; grind⟩
  have fail : batchBad is es cs gs = true := by
    apply List.any_eq_true.mpr
    refine ⟨_,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨mem,err⟩,rfl⟩,?_⟩
    change cancels (es.map (discrepancy is u)) gs = true
    unfold cancels
    rw [decide_eq_true_eq,← combineEq,discrepancy,ok]
    grind
  simp [good] at fail
#print axioms unbatch

def equations (w d : I → K) (target constant square x : K)
    (deep : Fin 6 → I → K) (responses diff : Fin 6 → K) : List (Equation I K) :=
  (lin w d x,roundClaim constant target square x) ::
    (List.finRange 6).map (fun i => (deep i,lin responses diff x i))

/-- Single interactive transition including the post-challenge batch.
Quantifier order matters. The DEEP exception set is fixed first. After
all seven claims are fixed at x, the batch exception is measured over
ordered weight tuples. Successful fold values exclude those exceptions.
The candidate may vary with the entire weight tuple. -/
theorem batchedFold15 (N W lanes : Nat) (code deep : List K)
    (geometry : geometry5 N W lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13) (np : ∀ c ∈ deep, c ≠ 0)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q) (all : ∀ x, x ∈ dom)
    (messages : List (Fin N → K)) (uniq : messages.Nodup) (full : ∀ u, u ∈ messages)
    (rs : List K) (nr : rs.length = n) (dr : rs.Nodup)
    (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K)
    (j : Nat) (hj : j < 4) :
    let is := List.finRange N
    let hit := nearRow N W code (fun x r => lin (recv r) (delta r) x)
    ∃ bad : List K → Bool, sumN (tuples dom 6) (fun s => bit (bad s)) * 2^250 ≤ q^6 ∧
    ∀ s ∈ tuples dom 6, bad s = false → ∃ len : s.length = 6,
    ∀ (responses diff : Fin 6 → K) (constant square : K),
    let eqs := fun x => equations w d target constant square x
      (samples (scalar N deep lanes) s len) responses diff
    ∃ batchError : K → List K → Bool,
      (∀ x, q * sumN (tuples dom 7) (fun gs => bit (batchError x gs)) ≤ 2^13*q^7) ∧
    ∀ (xs : List K) (_ : xs.Nodup) (cand : K → Fin N → K) (weights : K → List K),
    (∀ z ∈ xs, batchError z (weights z) = false) →
    (∀ z ∈ xs, dot (cand z) (combine (eqs z) (weights z)).1 is =
      (combine (eqs z) (weights z)).2) →
    (∀ z ∈ xs, a+(j+1)*64 ≤ sumN rs (fun r => bit (hit z (cand z) r))) →
    (¬ ∃ f : K → Fin N → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rs (fun r => bit (hit 0 (f 0) r && hit 1 (f 1) r))) →
    xs.length ≤ 7181 ∧ (xs.length+2*L)*q ≤ 2^15*q := by
  intro is hit
  let cs := fun x => messages.filter (fun u => decide (a ≤ sumN rs (fun r => bit (hit x u r))))
  have near : ∀ x, ∀ u ∈ cs x, a ≤ sumN rs (fun r => bit (hit x u r)) :=
    fun _ _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
  have sep := scalarSeparation N W lanes code deep geometry nc depth np dom nd sz all cs
    rs nr dr (fun x r => lin (recv r) (delta r) x) (fun x => uniq.filter _) near

  obtain ⟨bad,mass,step⟩ := scalarFold15 N W lanes code deep geometry nc depth np
    dom nd sz all messages uniq full rs nr dr recv delta w d target j hj
  refine ⟨bad,mass,?_⟩
  intro s hs good
  obtain ⟨len,bound⟩ := step s hs good
  refine ⟨len,?_⟩
  intro responses diff constant square eqs
  refine ⟨fun z => batchBad is (eqs z) (cs z),?_,?_⟩
  · intro z
    exact batchBudget is (eqs z) (by simp [eqs,equations]) (cs z) (sep.1 z) dom nd sz
  intro xs nodup cand weights clean ok cross noPrior
  have valid (z : K) (hz : z ∈ xs) :=
    unbatch is (eqs z) (cs z) (weights z) (clean z hz) (cand z)
      (List.mem_filter.mpr ⟨full _,_root_.decide_eq_true
        (Nat.le_trans (Nat.le_add_right _ _) (cross z hz))⟩) (ok z hz)
  apply bound responses diff constant square xs nodup cand _ _ cross noPrior
  · intro z hz
    funext i
    have hi : i ∈ List.finRange 6 := by
      apply List.mem_iff_get.mpr
      refine ⟨⟨i.val,by simp⟩,?_⟩
      apply Fin.ext
      simp
    exact valid z hz ((samples (scalar N deep lanes) s len i),lin responses diff z i)
      (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  · intro z hz
    exact valid z hz (lin w d z,roundClaim constant target square z) (by simp [eqs,equations])
#print axioms batchedFold15
end Fold15

namespace Fold15
open Adaptive AgreementLoss
/-- Uniform product of a work word and a challenge. The count on the
left is the number of pairs passing both checks. -/
theorem gateCount {U V : Type} (work : List U) (draw : List V)
    (pass : U → Bool) (err : V → Bool) :
    ((pairs work draw).filter (fun p => pass p.1 && err p.2)).length =
      (work.filter pass).length * (draw.filter err).length := by
  induction work with
  | nil => simp [pairs]
  | cons u us ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_map,List.length_map]
    have empty : draw.filter (fun _ => false) = [] := by simp [List.eq_nil_iff_forall_not_mem]
    cases h : pass u <;> simp [Function.comp_def,h,empty,Nat.add_mul,Nat.add_comm]

theorem fresh15 {U V : Type} (work : List U) (draw : List V)
    (pass : U → Bool) (err : V → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^49)
    (field : draw.length = q) (exceptions : (draw.filter err).length ≤ 7181+2*L) :
    q * ((pairs work draw).filter (fun p => pass p.1 && err p.2)).length ≤
      (pairs work draw).length := by
  rw [gateCount,pairSize,word,field]
  exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.mul_le_mul gate exceptions)) (by decide)

theorem freshBatch {U V : Type} (work : List U) (draw : List V)
    (pass : U → Bool) (err : V → Bool)
    (word : work.length = 2^64) (gate : (work.filter pass).length ≤ 2^51)
    (field : draw.length = q^7) (exceptions : q*(draw.filter err).length ≤ 2^13*q^7) :
    q * ((pairs work draw).filter (fun p => pass p.1 && err p.2)).length ≤
      (pairs work draw).length := by
  rw [gateCount,pairSize,word,field,Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul gate exceptions) (by decide)
#print axioms fresh15
#print axioms freshBatch
end Fold15
