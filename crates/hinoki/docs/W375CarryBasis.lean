/- After W375Pivots. Replace the seven constants with the seven
   intermediate folded claims. This change of coordinates never divides
   by a challenge, including at the switch. -/
import W375Pivots
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1100000

def incoming (bits : Nat → F) (d : Draws F) (r : Nat) :=
  gather (msg d r) (running bits d (fun _ => 0) 0 r) (2*half r)

def outgoing (bits : Nat → F) (d : Draws F) (r : Nat) :=
  gather (msg d (r+1)) (foldedVec (running bits d (fun _ => 0) 0 r)
    (d.fold ⟨r%8,by omega⟩)) (half r)

def coeff (bits : Nat → F) (d : Draws F) (r : Nat) (b : Bool) :=
  coeffAt bits d (fun _ => 0) 0 r b

def multiplier (d : Draws F) (r : Nat) :=
  if r = 3 then d.switchBatch 0 * factor d r 0 else factor d r 0

omit [DecidableEq F] in
theorem transition (bits : Nat → F) (d : Draws F) (r : Fin 8) (z : Z F) :
    dot z (outgoing bits d r.val) =
      step (dot z (incoming bits d r.val)) (dot z (coeff bits d r.val false))
        (dot z (coeff bits d r.val true)) (d.fold r) := by
  obtain ⟨a,b⟩ := pairRows z (msg d r.val) (weights bits d (fun _ => 0) r.val)
    (half r.val) 0 (d.fold r)
  unfold outgoing incoming running
  rw [show (⟨r.val%8,by omega⟩ : Fin 8) = r from Fin.ext (Nat.mod_eq_of_lt r.isLt),msgNext,← b,foldIdentity,a]
  rfl

omit [DecidableEq F] in
theorem carry (bits : Nat → F) (d : Draws F) (z : Z F) (h : ZeroBatches z bits d)
    (r : Fin 8) :
    dot z (incoming bits d (r.val+1)) = multiplier d r.val * dot z (outgoing bits d r.val) := by
  have b : Van z (msg d (r.val+1)) (half r.val) (dots bits d r.val) := by
    rw [msgNext]
    exact sumVan (List.range (if r.val < 4 then 6 else 5)) (fun j => factor d r.val (j+1))
      (fun j => deep bits r.val (sample d r.val j))
      (fun j hj => foldVan _ _ _ _ _ (h.pairs r.val r.isLt j (List.mem_range.mp hj)))
  have e : 2*half (r.val+1) = half r.val := by
    unfold half
    conv => rhs; rw [show 15-r.val = (15-(r.val+1))+1 by omega,Nat.pow_succ']
  unfold incoming outgoing multiplier
  rw [e,show (⟨r.val%8,by omega⟩ : Fin 8) = r from Fin.ext (Nat.mod_eq_of_lt r.isLt),nextWeight]
  unfold Van at b
  split
  next hr =>
    have a : Van z (msg d (r.val+1)) (half r.val) (switchExtra bits d) := by
      rw [hr]; exact extraVan h
    unfold Van at a
    rw [blend,blend,b,a]; grind
  next => rw [blend,b]; grind

def desired (d : Draws F) (c q : Nat → F) : Nat → F
  | 0 => 0
  | r+1 => multiplier d r *
      step (desired d c q r) (c r) (q r) (d.fold ⟨r%8,by omega⟩)

def FreeClaims (bits : Nat → F) (d : Draws F) :=
  ∀ q t : Nat → F, ∃ z, Silent (fixed (scheduleAt bits d)) z ∧
    (∀ r < 8, dot z (coeff bits d r true) = q r) ∧
    ∀ r < 7, dot z (outgoing bits d r) = t r

omit [IsCharP F 2] in
theorem silentBatches (bits : Nat → F) (d : Draws F) (z : Z F)
    (f : Silent (fixed (scheduleAt bits d)) z) : ZeroBatches z bits d := by
  apply (unpackFixed bits d (fun _ => 0) z _).1
  intro a ha
  unfold Holds
  rw [f a ha]
  simp only [fixed,block,List.mem_append,List.mem_flatMap,List.mem_ofFn] at ha
  rcases ha with ((((((⟨i,rfl⟩|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩) <;> rfl

omit [DecidableEq F] in
theorem incomingZero (bits : Nat → F) (d : Draws F) (z : Z F) (zero : ZeroBatches z bits d) :
    dot z (incoming bits d 0) = 0 := by
  have p := sumVan (List.finRange 2) d.pinBatch
    (fun j => interleaved bits 16 (d.pins j)) (fun j _ => zero.pins j)
  have val : running bits d (fun _ => 0) 0 0 =
      fun i => W375Projection.sum (fun j => d.pinBatch j *
        interleaved bits 16 (d.pins j) i) (List.finRange 2) := by
    funext i; simp only [running,evalVec,weights,Line.eval]; grind
  rw [incoming,val]
  exact p

theorem ofFreeClaims (bits : Nat → F) (d : Draws F) (h : FreeClaims bits d) :
    independentAt bits d := by
  intro y
  let c := fun r : Nat => y ⟨(2*r)%15,by omega⟩
  let q := fun r : Nat => y ⟨min (2*r+1) 14,by omega⟩
  let t := fun r : Nat =>
    step (desired d c q r) (c r) (q r) (d.fold ⟨r%8,by omega⟩)
  obtain ⟨z,f,quad,out⟩ := h q t
  have zero := silentBatches bits d z f
  have inc (r : Nat) (hr : r < 8) : dot z (incoming bits d r) = desired d c q r := by
    cases r with
    | zero =>
      exact incomingZero bits d z zero
    | succ r =>
      rw [carry bits d z zero ⟨r,by omega⟩,out r (by omega)]
      rfl
  have con (r : Nat) (hr : r < 7) : dot z (coeff bits d r false) = c r := by
    have eq := transition bits d ⟨r,by omega⟩ z
    dsimp only at eq
    rw [inc r (by omega),quad r (by omega),out r hr] at eq
    simp only [t,step,Nat.mod_eq_of_lt (show r < 8 by omega)] at eq
    grind
  refine ⟨z,f,fun j => ?_⟩
  change dot z (coeff bits d (j.val/2) (isQuad j)) = y j
  unfold isQuad
  by_cases hj : j.val%2 = 1 ∨ j.val = 14
  · rw [decide_eq_true hj,quad _ (by omega)]
    exact congrArg y (Fin.ext (by simp only; omega))
  · rw [decide_eq_false hj,con _ (by omega)]
    exact congrArg y (Fin.ext (by simp only; omega))

#print axioms ofFreeClaims
end Layer.BatchLine
