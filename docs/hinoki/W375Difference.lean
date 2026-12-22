/- Build the joint correction for two inputs having the same opening.
   No use of a future challenge in the offsets. Check after W375Carry. -/
import W375Carry
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening Schedule
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 220000

def pairs (bits : Nat → F) (d : Draws F) (v : Vec F) (x : F) (r : Nat) :=
  (cellsAt (msg d r) (weights bits d v r) (half r)).map (atPoint x)

def coeffAt (bits : Nat → F) (d : Draws F) (v : Vec F) (x : F) (r : Nat) (b : Bool) :=
  rows (if b then quadratic else constant) (pairs bits d v x r)

theorem transportZero (bits : Nat → F) (d : Draws F) (v : Vec F) (x : F) (z : Z F)
    (init : Van z input 65536 v) (h : ZeroBatches z bits d)
    (hc : ∀ r < 7, dot z (coeffAt bits d v x r false) = 0)
    (hd : ∀ r < 8, dot z (coeffAt bits d v x r true) = 0)
    (endZero : ∀ i < 256, dot z (msg d 8 i) = 0) :
    dot z (coeffAt bits d v x 7 false) = 0 := by
  have pair (r : Fin 8) :
      dot z (gather (msg d (r.val+1)) (foldedVec (running bits d v x r.val) (d.fold r))
        (half r.val)) =
      step (dot z (gather (msg d r.val) (running bits d v x r.val) (2*half r.val)))
        (dot z (coeffAt bits d v x r.val false)) (dot z (coeffAt bits d v x r.val true))
        (d.fold r) := by
    obtain ⟨a,b⟩ := pairRows z (msg d r.val) (weights bits d v r.val) (half r.val) x (d.fold r)
    rw [msgNext]
    unfold running
    rw [← b,foldIdentity,a]
    rfl
  have beforeZero (n : Nat) (lt : n ≤ 7) :
      Van z (msg d n) (2*half n) (running bits d v x n) := by
    induction n with
    | zero =>
      have p := sumVan (List.finRange 2) d.pinBatch
        (fun j => interleaved bits 16 (d.pins j)) (fun j _ => h.pins j)
      have val : running bits d v x 0 =
          fun i => x*v i + W375Projection.sum (fun j => d.pinBatch j *
            interleaved bits 16 (d.pins j) i) (List.finRange 2) := by
        funext i; simp only [running,evalVec,weights,Line.eval]; grind
      rw [val]
      exact combineVan x init p
    | succ n ih =>
      have e : 2*half (n+1) = half n := by
        unfold half
        conv => rhs; rw [show 15-n = (15-(n+1))+1 by omega,Nat.pow_succ']
      rw [e]
      apply carryVan h v x ⟨n,by omega⟩
      have b := ih (by omega)
      unfold Van at b
      have eq := pair ⟨n,by omega⟩
      simp only [b,hc n (by omega),hd n (by omega),step] at eq
      exact eq.trans (by grind)
  have finish (w : Vec F) (n : Nat) (le : n ≤ 256) : dot z (gather (msg d 8) w n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gatherSucc,ih (by omega),endZero n (by omega)]; grind
  have last := pair ⟨7,by decide⟩
  have b := beforeZero 7 (by decide)
  unfold Van at b
  simp only [b,hd 7 (by decide),step] at last
  have eq := finish (foldedVec (running bits d v x 7) (d.fold ⟨7,by decide⟩)) (half 7) (by decide)
  exact (show _ from by rw [eq] at last; grind)


variable [DecidableEq F]

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem extract {P : Q F → Prop} (s : Wide F) (h : ∀ q ∈ fixed s, P q) :
    (∀ i, P (s.pins i)) ∧ (∀ i j, P (s.deep₁ i j)) ∧
    (∀ i, P (s.switchPins i)) ∧ (∀ i j, P (s.first i j)) ∧
    (∀ i j, P (s.deep₂ i j)) ∧ (∀ i, P (s.message i)) := by
  have pin (i) : P (s.pins i) := by
    apply h; simp only [fixed,List.mem_append]
    left; left; left; left; left; left; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have blk {n m : Nat} (a : Fin n → Fin m → Q F) (i j) : a i j ∈ block a :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  have one (i j) : P (s.deep₁ i j) := by
    apply h; simp only [fixed,List.mem_append]
    left; left; left; left; left; right; exact blk _ i j
  have sw (i) : P (s.switchPins i) := by
    apply h; simp only [fixed,List.mem_append]
    left; left; left; left; right; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have first (i j) : P (s.first i j) := by
    apply h; simp only [fixed,List.mem_append]
    left; left; left; right; exact blk _ i j
  have two (i j) : P (s.deep₂ i j) := by
    apply h; simp only [fixed,List.mem_append]
    left; left; right; exact blk _ i j
  have fin (i) : P (s.message i) := by
    apply h; simp only [fixed,List.mem_append]
    left; right; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  exact ⟨pin,one,sw,first,two,fin⟩

-- Extract the equations by membership, preserving repetitions.
attribute [local irreducible] gather msg novel deepRow cellsAt
omit [IsCharP F 2] in
theorem unpackFixed (bits : Nat → F) (d : Draws F) (v : Vec F) (z : Z F)
    (h : ∀ q ∈ fixed (wide bits d v), Holds z q) :
    ZeroBatches z bits d ∧ ∀ i < 256, dot z (msg d 8 i) = 0 := by
  obtain ⟨pin,one,sw,first,two,fin⟩ := extract (wide bits d v) h
  simp only [wide,Holds,leaf] at pin one sw first two fin
  refine ⟨⟨pin,?_,sw,fun i j hj => first i ⟨j,hj⟩⟩,fun i hi => fin ⟨i,hi⟩⟩
  intro r hr j hj k
  have e : dot z (deepRow bits d r (2*j+k.val)) = 0 := by
    split at hj
    next h₁ => exact one ⟨r,h₁⟩ ⟨2*j+k.val,by omega⟩
    next h₁ =>
      have a : dot z (deepRow bits d (r-4+4) (2*j+k.val)) = 0 :=
        two ⟨r-4,by omega⟩ ⟨2*j+k.val,by omega⟩
      rw [show r-4+4=r by omega] at a
      exact a
  rw [deepRow,show (2*j+k.val)%2 = k.val by omega,show (2*j+k.val)/2=j by omega] at e
  exact e


theorem forced (bits : Nat → F) (d : Draws F) (v : Vec F) (x : F) (z : Z F)
    (init : Van z input 65536 v)
    (h : ∀ q ∈ fixed (wide bits d v), Holds z q)
    (m : ∀ j, Holds z (moving (wide bits d v) x j)) :
    ∀ q ∈ wire (wide bits d v) x, Holds z q := by
  intro q hq
  rcases slots _ _ _ hq with a|⟨j,rfl⟩|rfl
  · exact h q a
  · exact m j
  obtain ⟨b,e⟩ := unpackFixed bits d v z h
  have get (j : Slot) : dot z (coeffAt bits d v x (roundOf j).val (isQuad j)) = 0 := m j
  refine transportZero bits d v x z init b ?_ ?_ e
  · intro r hr
    let j : Slot := ⟨2*r,by omega⟩
    have a := get j
    rw [show (roundOf j).val=r by simp only [roundOf,j]; omega,
      show isQuad j = false by simp only [isQuad,j,decide_eq_false_iff_not]; omega] at a
    exact a
  · intro r hr
    let j : Slot := ⟨min (2*r+1) 14,by omega⟩
    have a := get j
    rw [show (roundOf j).val=r by simp only [roundOf,j]; omega,
      show isQuad j = true by simp only [isQuad,j,decide_eq_true_eq]; omega] at a
    exact a

end Layer.Concrete
