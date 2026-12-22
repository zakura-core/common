/- After W375CarryBasis. A change that disappears at a fold cannot
   affect later rounds. Use one direction at round zero and two per
   subsequent round, working backwards from the final message. -/
import W375CarryBasis
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1000000

def Stops (bits : Nat → F) (d : Draws F) (r : Nat) (z : Z F) :=
  Silent (fixed (scheduleAt bits d)) z ∧ ∀ i < half r, dot z (msg d (r+1) i) = 0

-- The incoming coordinate for a step is the previous folded claim,
-- before the next batch multiplier is applied.
def prev (bits : Nat → F) (d : Draws F) (r : Nat) := outgoing bits d (r-1)

def LocalRank (bits : Nat → F) (d : Draws F) :=
  (∃ z, Stops bits d 0 z ∧ dot z (coeff bits d 0 true) ≠ 0) ∧
  ∀ r, 0 < r → r < 8 → ∃ u v, Stops bits d r u ∧ Stops bits d r v ∧
    dot u (coeff bits d r true) * dot v (prev bits d r) +
    dot v (coeff bits d r true) * dot u (prev bits d r) ≠ 0

omit [IsCharP F 2] [DecidableEq F] in
theorem vanishGather (z : Z F) (m : Words F) (n : Nat) (w : Vec F)
    (h : ∀ i < n, dot z (m i) = 0) : dot z (gather m w n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gatherSucc,ih (fun i hi => h i (by omega)),h n (by omega)]; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem vanishQuad (bits : Nat → F) (d : Draws F) (r : Nat) (z : Z F)
    (h : ∀ i < 2*half r, dot z (msg d r i) = 0) : dot z (coeff bits d r true) = 0 := by
  suffices aux : ∀ n ≤ half r, dot z (rows quadratic
      ((cellsAt (msg d r) (weights bits d (fun _ => 0) r) n).map (atPoint 0))) = 0 from
    aux _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (by omega)
    simp only [cellsAt,rows] at e ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,List.flatMap_append,
      List.flatMap_singleton,appendDot,e,quadratic,atPoint,scaleDot,
      h (2*n) (by omega),h (2*n+1) (by omega)]
    grind

omit [IsCharP F 2] in
theorem later (bits : Nat → F) (d : Draws F) (r : Nat) (z : Z F) (h : Stops bits d r z)
    (k : Nat) (lo : r < k) (hi : k < 8) :
    dot z (coeff bits d k true) = 0 ∧ dot z (prev bits d k) = 0 := by
  have halved (n : Nat) (hn : n < 8) : 2*half (n+1) = half n := by
    unfold half
    conv => rhs; rw [show 15-n = (15-(n+1))+1 by omega,Nat.pow_succ']
  have silent (n : Nat) (low : r ≤ n) (high : n < 8) :
      ∀ i < half n, dot z (msg d (n+1) i) = 0 := by
    induction n with
    | zero => rw [show r = 0 by omega] at h; exact h.2
    | succ n ih =>
      by_cases eq : r = n+1
      · rw [eq] at h; exact h.2
      have old := ih (by omega) (by omega)
      rw [← halved n (by omega)] at old
      intro i hi
      rw [msgNext d ⟨n+1,high⟩,foldWords,linRow,appendDot]
      rw [old (2*i+1) (by omega),old (2*i) (by omega)]
      grind
  cases k with
  | zero => omega
  | succ k =>
    have e := silent k (by omega) (by omega)
    refine ⟨vanishQuad bits d (k+1) z ?_,vanishGather _ _ _ _ e⟩
    rw [halved k (by omega)]; exact e

omit [IsCharP F 2] in
theorem stopsAdd {bits : Nat → F} {d : Draws F} {r : Nat} {u v : Z F}
    (a : Stops bits d r u) (b : Stops bits d r v) (x : F) : Stops bits d r (axpy x u v) := by
  constructor
  · intro q hq; rw [dotAdd,a.1 q hq,b.1 q hq]; grind
  · intro i hi; rw [dotAdd,a.2 i hi,b.2 i hi]; grind
omit [IsCharP F 2] in
theorem stopsScale {bits : Nat → F} {d : Draws F} {r : Nat} {u : Z F}
    (a : Stops bits d r u) (x : F) : Stops bits d r (axpy x u (fun _ => 0)) :=
  stopsAdd a ⟨fun _ _ => zeroDot _,fun _ _ => zeroDot _⟩ x

theorem localSolve {bits : Nat → F} {d : Draws F} (h : LocalRank bits d)
    (r : Nat) (hr : r < 8) (x y : F) :
    ∃ z, Stops bits d r z ∧ dot z (coeff bits d r true) = x ∧
      (0 < r → dot z (prev bits d r) = y) := by
  by_cases e : r = 0
  · subst r
    obtain ⟨u,s,nz⟩ := h.1
    refine ⟨_,stopsScale s (x * (dot u (coeff bits d 0 true))⁻¹),?_,by omega⟩
    rw [dotAdd,zeroDot]
    have := Field.inv_mul_cancel nz; grind
  obtain ⟨u,v,s,t,nz⟩ := h.2 r (by omega) hr
  let a := dot u (coeff bits d r true)
  let b := dot v (coeff bits d r true)
  let c := dot u (prev bits d r)
  let f := dot v (prev bits d r)
  let m := (a*f+b*c)⁻¹
  let k := m*(x*f+y*b)
  let l := m*(x*c+y*a)
  have inv : m*(a*f+b*c) = 1 := Field.inv_mul_cancel nz
  refine ⟨_,stopsAdd s (stopsScale t l) k,?_,fun _ => ?_⟩
  · rw [dotAdd,dotAdd,zeroDot]
    change k*a+(l*b+0) = x
    unfold k l; grind
  · rw [dotAdd,dotAdd,zeroDot]
    change k*c+(l*f+0) = y
    unfold k l; grind

theorem localClaims {bits : Nat → F} {d : Draws F} (h : LocalRank bits d) :
    FreeClaims bits d := by
  intro q t
  have solve (n : Nat) (hn : n ≤ 8) :
      ∃ z, Silent (fixed (scheduleAt bits d)) z ∧
        ∀ k, 8-n ≤ k → k < 8 → dot z (coeff bits d k true) = q k ∧
          (0 < k → dot z (prev bits d k) = t (k-1)) := by
    induction n with
    | zero => exact ⟨fun _ => 0,fun _ _ => zeroDot _,fun _ _ _ => by omega⟩
    | succ n ih =>
      obtain ⟨z,f,old⟩ := ih (by omega)
      let r := 8-(n+1)
      obtain ⟨u,s,a,b⟩ := localSolve h r (by unfold r; omega)
        (q r + dot z (coeff bits d r true)) (t (r-1) + dot z (prev bits d r))
      refine ⟨axpy 1 u z,fun l hl => ?_,fun k lo hi => ?_⟩
      · rw [dotAdd,s.1 l hl,f l hl]; grind
      by_cases eq : k = r
      · subst k
        constructor
        · rw [dotAdd,a]; grind
        · intro pos; rw [dotAdd,b pos]; grind
      · have lt : r < k := by unfold r at *; omega
        obtain ⟨c,e⟩ := later bits d r u s k lt hi
        obtain ⟨g,j⟩ := old k (by unfold r at lt; omega) hi
        constructor
        · rw [dotAdd,c,g]; grind
        · intro pos; rw [dotAdd,e,j pos]; grind
  obtain ⟨z,f,hit⟩ := solve 8 (by decide)
  exact ⟨z,f,fun r hr => (hit r (by omega) hr).1,
    fun r hr => (hit (r+1) (by omega) (by omega)).2 (by omega)⟩

theorem independentOfLocalRank {bits : Nat → F} {d : Draws F} (h : LocalRank bits d) :
    independentAt bits d := ofFreeClaims bits d (localClaims h)

#print axioms independentOfLocalRank
end Layer.BatchLine
