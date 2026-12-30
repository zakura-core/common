/-
Fold15 — standalone Lean 4.24.0, Std only. Run lean -DwarningAsError=true Fold15.lean.
Start with Fold15.noPrior15 at the end of the file. The Fold15 section
discharges quadratic and row uniqueness for arbitrary common linear
matrices, and adds a root count, batching and fresh-trial accounting.

Scope. The main theorem bounds one successful challenge set after
unbatching on the good DEEP event. Lists enumerate distinct successful
field values. Choose one successful candidate per value. The previous
claim is the sum of the endpoint dot products on the same index list.
The two endpoint vectors are arbitrary. The concrete code must restrict
the index list to the occupied prefix and reconstruct padding correctly.
Encode a row agreement as equality of the entire vector of lanes.
The received row and DEEP responses are given by intercept and slope.
The threshold at j=0 is 57886 and at j=4 is 58142.

Outstanding links. Instantiate the matrices and field from Rust, show
the residual polynomials have the required degree and nonzero evaluation,
enumerate the residuals using the Johnson lists fixed before DEEP, and
link the sampled tuples to the separation premise. Batch lemmas assume
the permutation of weights and cover of errors by inconsistent candidates.
The chain and trial lemmas are generic. They require the actual state
transition, tree switch, query argument, and a Fiat-Shamir reduction.
The theorem does not certify a full implementation or a deployment change.
-/
import Std
/- Numerical certificates for fresh samples at each binary fold.
5x5 fixture in common/crates/hinoki/docs/research/beep-query-budget.md.
Agreement is raised FORWARD. The input threshold remains unchanged. -/
namespace AgreementLoss
def q : Nat := 2^128
def n : Nat := 524288
def a : Nat := 57886
def L : Nat := 6340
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
theorem small : checks 1 233203 18 := by decide
theorem wide : checks 64 8192 15 := by decide
theorem tight : checks 80 5760 15 := by decide
theorem noExtraTerm : 8192-1 ≤ 2^13 ∧ 8192-1+2*L = 20871 := by decide
theorem threshold (s t g j : Nat) (ok : checks s t g) (hj : 1 ≤ j) :
    n-(a+j*s) ≤ (t-2)*(s+1) := by
  exact Nat.le_trans (Nat.sub_le_sub_left
    (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right s hj) a) n)
    ok.2.2.1

-- Interleaved Johnson overlap 6384 - 1. The same cap works as
-- thresholds grow by monotonicity of the underlying candidate sets.
theorem fixture :
    n * (a-6383) / (a*a-n*6383) = L ∧ n-a < n-6383 ∧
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
    passes 57890 35 = true ∧ passes 58142 35 = true ∧
    passes 58142 34 = false ∧ passes 58206 35 = true := by decide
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
    xs.length ≤ 7175 ∨ ∃ f, old f ∧ a+j*64 ≤ sumN rows (fun r => bit (agree f r)) := by
  by_cases sm : xs.length ≤ 7175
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
theorem work : (7175+2*L)*2^128 ≤ 2^15*q ∧ 7175 ≤ 2^13 ∧
    4*2^19 - 4*2^15 = 1966080 := by decide
#print axioms line
#print axioms separationBudget
#print axioms work
end Adaptive

/- Instantiation guide and limits (5x5 fixture only).

Fix the received word and all prior transcript choices BEFORE sampling.
For every possible x form the list of next-level coefficient vectors
agreeing on at least A+64 projected rows, where A = 57886 + 64*j.
These lists ignore the DEEP responses and the round polynomial. The
Johnson bound uses lane degree <6384 at every binary fold, since lanes
combine at a common row coordinate. The list size is at most 6340.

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
k*(A+64) ≤ n+(k-1)*M, so 65*k ≤ n-A+1 ≤ 466403.

Rust blob f810b8d723a61c4485fa5bc849f4202bd118a43a lines 1097-1229:
points precede responses, round coefficients precede fold nonce, and
batch weights follow a separate nonce. At a fixed x and transcript,
a candidate violating an unbatched equation passes a random linear
combination with probability 1/q, by conditioning on all weights except
one with nonzero discrepancy. Union over L candidates costs L/q.
Accounting for this separate gate, query transfer at the tree switch,
and adaptive random-oracle queries remains external. Rejecting zero
on fold one can only remove successes for an unconditioned draw.

This guide is mathematical prose. The concrete Rust maps, degree facts,
list decoding and Fiat-Shamir compilation remain external.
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
    xs.length ≤ 7175 ∨ ∃ f : K → I → K,
      (dot (f 0) (lin w d 0) is + dot (f 1) (lin w d 1) is = target) ∧
      a+j*64 ≤ sumN rows (fun r => bit
        (same (fun i => dot (f 0) (matrix r i) is) (lin (recv r) (delta r) 0) &&
         same (fun i => dot (f 1) (matrix r i) is) (lin (recv r) (delta r) 1))) := by
  let fp := fun u i => dot u (deep i) is
  let enc := fun r u i => dot u (matrix r i) is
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
      dotLinear is (matrix r) _ _ _
    have h (s : K) : hit s (join x y s u v) r = true ↔
        lin left right s = lin (recv r) (delta r) s := by
      unfold hit
      rw [eqSame,e]
    have all (s : K) : hit s (join x y s u v) r = true := by
      apply (h s).mpr
      rw [← affine z t s left right nz,(h z).mp hz,(h t).mp ht,affine z t s _ _ nz]
    simp [all] at miss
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
theorem fold15 (k : Nat) (hk : k ≤ 7175) :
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
    7175+2*L = 19855 ∧ 2^15-19855 = 12913 ∧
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
    xs.length ≤ 7175 ∧ (xs.length+2*L)*q ≤ 2^15*q := by
  have r := fold is rows nr matrix recv delta deep responses diff w d
    constant target square j hj xs nd cand allowed sep ok sc cross
  have k := r.resolve_right noPrior
  exact ⟨k,fold15 _ k⟩
#print axioms noPrior15
end Fold15
