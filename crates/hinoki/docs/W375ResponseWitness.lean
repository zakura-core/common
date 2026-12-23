/- After W375LocalRank. Construct responses to the seven intermediate
   claims and eight quadratics without demanding that the intermediate
   messages themselves vanish. -/
import W375LocalRank
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1100000

def enter (d : Draws F) (t : Nat → F) (r : Nat) :=
  if r = 0 then 0 else multiplier d (r-1) * t (r-1)

-- Solve the fold equation for the constant, whose coefficient is one.
def encode (d : Draws F) (q t : Nat → F) (j : Slot) :=
  let r := roundOf j
  if isQuad j then q r.val else
    t r.val + step (enter d t r.val) 0 (q r.val) (d.fold r)

def response (bits : Nat → F) (d : Draws F) (q t : Nat → F) :=
  realize (scheduleAt bits d) (encode d q t) 15

theorem responseSpec (bits : Nat → F) (d : Draws F)
    (pass : independentTest (scheduleAt bits d) = true) (q t : Nat → F) :
    let z := response bits d q t
    Silent (fixed (scheduleAt bits d)) z ∧
      (∀ r < 8, dot z (coeff bits d r true) = q r) ∧
      ∀ r < 7, dot z (outgoing bits d r) = t r := by
  let z := response bits d q t
  obtain ⟨f,m⟩ := realizePrefix _ (encode d q t) pass 15 (by decide)
  have zero := silentBatches bits d z f
  have hit (j : Slot) :
      dot z (coeff bits d (roundOf j).val (isQuad j)) = encode d q t j := m j j.isLt
  have quad (r : Nat) (hr : r < 8) : dot z (coeff bits d r true) = q r := by
    let j : Slot := ⟨min (2*r+1) 14,by omega⟩
    have a := hit j
    have e : roundOf j = ⟨r,hr⟩ := Fin.ext (by simp only [roundOf,j]; omega)
    have b : isQuad j = true := by simp only [isQuad,j,decide_eq_true_eq]; omega
    simpa only [encode,e,b,ite_true] using a
  refine ⟨f,quad,?_⟩
  intro r hr
  change dot z (outgoing bits d r) = t r
  have one (n : Nat) (hn : n < 7) (inc : dot z (incoming bits d n) = enter d t n) :
      dot z (outgoing bits d n) = t n := by
    let j : Slot := ⟨2*n,by omega⟩
    let i : Fin 8 := ⟨n,by omega⟩
    have e : roundOf j = i := Fin.ext (by simp only [roundOf,j,i]; omega)
    have b : isQuad j = false := by simp only [isQuad,j,decide_eq_false_iff_not]; omega
    have a := hit j
    simp only [encode,e,b,Bool.false_eq_true,ite_false] at a
    have eq := transition bits d i z
    rw [a,quad _ i.isLt] at eq
    change dot z (incoming bits d i.val) = enter d t i.val at inc
    rw [inc] at eq
    simp only [step,i] at eq
    grind
  induction r with
  | zero =>
    apply one 0 hr
    rw [incomingZero bits d z zero]; simp [enter]
  | succ r ih =>
    apply one (r+1) hr
    rw [carry bits d z zero ⟨r,by omega⟩,ih (by omega)]
    simp [enter]

def unitQ (bits : Nat → F) (d : Draws F) (r : Nat) :=
  response bits d (fun k => if k = r then 1 else 0) (fun _ => 0)

def unitPrev (bits : Nat → F) (d : Draws F) (r : Nat) :=
  response bits d (fun _ => 0) (fun k => if k+1 = r then 1 else 0)

theorem unitQSpec (bits : Nat → F) (d : Draws F)
    (pass : independentTest (scheduleAt bits d) = true) (r : Nat) (hr : r < 8) :
    let u := unitQ bits d r
    Preserves bits d r u ∧ dot u (coeff bits d r true) = 1 ∧
      (0 < r → dot u (prev bits d r) = 0) := by
  obtain ⟨f,q,t⟩ := responseSpec bits d pass (fun k => if k = r then 1 else 0) (fun _ => 0)
  refine ⟨⟨f,fun k lo hi => ?_⟩,(q r hr).trans (ite_eq_left rfl),fun _ => t (r-1) (by omega)⟩
  exact ⟨(q k hi).trans (ite_eq_right (by omega)),t (k-1) (by omega)⟩

theorem unitPrevSpec (bits : Nat → F) (d : Draws F)
    (pass : independentTest (scheduleAt bits d) = true) (r : Nat) (pos : 0 < r) (hr : r < 8) :
    let v := unitPrev bits d r
    Preserves bits d r v ∧ dot v (coeff bits d r true) = 0 ∧ dot v (prev bits d r) = 1 := by
  obtain ⟨f,q,t⟩ := responseSpec bits d pass (fun _ => 0) (fun k => if k+1 = r then 1 else 0)
  refine ⟨⟨f,fun k lo hi => ?_⟩,q r hr,(t (r-1) (by omega)).trans (ite_eq_left (by omega))⟩
  exact ⟨q k hi,(t (k-1) (by omega)).trans (ite_eq_right (by omega))⟩

-- Each of the seven two-by-two response matrices is the identity.
theorem responseIff (bits : Nat → F) (d : Draws F) :
    ResponseRank bits d ↔ independentAt bits d := by
  refine ⟨independentOfResponseRank,fun h => ?_⟩
  have pass := (concreteIndependence bits d).2 h
  obtain ⟨a,b,_⟩ := unitQSpec bits d pass 0 (by decide)
  refine ⟨⟨_,a,by rw [b]; grind⟩,fun r pos hr => ?_⟩
  obtain ⟨u,c,e⟩ := unitQSpec bits d pass r hr
  obtain ⟨v,f,g⟩ := unitPrevSpec bits d pass r pos hr
  refine ⟨_,_,u,v,?_⟩
  rw [c,e pos,f,g]; grind

#print axioms responseIff
end Layer.BatchLine
