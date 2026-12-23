/- A single first-query row always has zero majorities, even outside the final message span. -/
import W375LaterTests
import W375BasisBits
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def padPair (d : Draws F) : Z F
  | .inl i => if i.val = 0 then d.fold 0 else if i.val = 1 then 1+d.fold 0 else 0
  | .inr _ => 0

omit [DecidableEq F] [IsCharP F 2] in
theorem padInput (d : Draws F) (k : Nat) (hk : k < 65536) :
    dot (padPair d) (input k) = if k = 0 then d.fold 0 else if k = 1 then 1+d.fold 0 else 0 := by
  simp only [input,loc,dot]
  split <;> simp only [padPair] <;> grind

attribute [local irreducible] msg novel

omit [DecidableEq F] in
theorem padLater (d : Draws F) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 8)
    (k : Nat) (hk : k < 2^(16-n)) : dot (padPair d) (msg d n k) = 0 := by
  apply propagateZero d _ _ n lo hi k hk
  intro i hi
  simp only [foldWords,scaleDot,appendDot]
  rw [padInput d _ (by omega),padInput d _ (by omega)]
  grind

omit [DecidableEq F] [IsCharP F 2] in
theorem firstLanePad (d : Draws F) (w : Vec F) (n : Nat) (pos : 0 < n) (le : n ≤ 4096) :
    dot (padPair d) (gather (lane input 16 0) w n) = w 0 * d.fold 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gatherSucc]
    unfold lane at *
    rw [padInput d _ (by omega)]
    by_cases e : n = 0
    · subst n; simp only [gather,List.range_zero,List.flatMap_nil,dot,Nat.mul_zero,
        Nat.add_zero,ite_true]; grind
    · rw [ih (by omega) (by omega)]; grind

def firstLane (bits : Nat → F) (d : Draws F) (z : Z F) :=
  dot z ((wide bits d (fun _ => 0)).first 0 0).row

theorem queryOutside (bits : Nat → F) (d : Draws F) (h : Interior d) :
    ¬InRows (List.ofFn (messages d)) (firstLane bits d) := by
  intro inside
  have zero := inside.2 (padPair d) (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact padLater d 8 (by decide) (by decide) i.val i.isLt)
  have unit (x : F) (n : Nat) : novel bits x n 0 = 1 := by
    induction n with
    | zero => unfold novel; rfl
    | succ n ih => simp [novel,ih]
  simp only [firstLane,wide,leaf,Fin.val_zero] at zero
  rw [firstLanePad d _ _ (by decide) (by decide),unit] at zero
  have := (h 0).1
  grind

#print axioms queryOutside


-- These are the evaluation-only conditions of remainingSpread.
-- They leave out the column, short representation and anchor tests.
def MajorityPattern (bits : Nat → F) (d : Draws F) :=
  ∃ g, InRows (evaluations (wide bits d (fun _ => 0))) g ∧
    ¬InRows (List.ofFn (messages d)) g ∧
    floorSum d g < 17820 ∧ (spreadBlocks d g).length ≤ 139 ∧
    ∀ b ∉ spreadBlocks d g, ∃ c, deviations d g b c < 128 ∧
      ∀ t, deviations d g b t < 128 → t = c

theorem patternNecessary (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (r : Raw) (v : Scales F) (h : Interior d) (bad : Remaining p bits d r v) :
    MajorityPattern bits d :=
  remainingSpread p bits d r v h bad

theorem queryPattern (bits : Nat → F) (d : Draws F) (h : Interior d) :
    MajorityPattern bits d := by
  let s := wide bits d (fun _ => 0)
  let g := firstLane bits d
  have lin : Lin g := fun k x y => dotAdd k x y _
  have span : InRows [s.first 0 0] g := ⟨lin,fun z hz => hz (s.first 0 0) (by simp)⟩
  have small (b : DataBlock) : blockLive g b ≤ 16 := by
    apply restrictedSize bits d [0] [s.first 0 0] _ g span b
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact .inr (.inl ⟨0,0,by simp,rfl⟩)
  have zero (b : DataBlock) : deviations d g b 0 ≤ 16 := by
    rw [← adjusted d g g b 0 (by intro l; grind)]
    exact small b
  have cost (b : DataBlock) := Nat.le_trans (distanceLe d h g b 0) (zero b)
  refine ⟨g,⟨lin,?_⟩,queryOutside bits d h,?_,?_,?_⟩
  · intro z hz
    have mem : s.first 0 0 ∈ block s.first :=
      List.mem_flatMap.mpr ⟨0,List.mem_finRange _,List.mem_ofFn.mpr ⟨0,rfl⟩⟩
    exact hz (s.first 0 0) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ mem)))
  · have bd := sumBound (List.finRange 248) (distance d g) (fun _ => 16) 1 1
      (by intro b _; rw [Nat.one_mul,Nat.one_mul]; exact cost b)
    simp only [Nat.one_mul,tally,Schedule.sumConst,List.length_finRange] at bd
    unfold floorSum tally; omega
  · unfold spreadBlocks
    rw [List.filter_eq_nil_iff.mpr (by
      intro b _; simp only [decide_eq_true_eq]; have := cost b; omega)]
    simp
  · intro b _
    have low := zero b
    refine ⟨0,by omega,?_⟩
    intro t ht
    apply Classical.byContradiction
    intro ne
    have := twoCosts d h g b t 0 ne
    omega

omit [DecidableEq F] [IsCharP F 2] in
theorem countFull {A : Type} (xs : List A) (p : A → Prop) (all : ∀ x, p x) :
    count xs p = xs.length := by
  classical
  unfold count
  rw [List.filter_eq_self.mpr (by intro x _; exact _root_.decide_eq_true (all x))]

theorem patternMass (bits : Nat → F) (e : Experiment F) :
    count e.draws (fun d => Interior d ∧ MajorityPattern bits d) = count e.draws Interior ∧
    (2^128-16) * e.draws.length ≤ 2^128 * count e.draws (MajorityPattern bits) := by
  constructor
  · rw [show (fun d => Interior d ∧ MajorityPattern bits d) = Interior from
      funext fun d => propext ⟨And.left,fun h => ⟨h,queryPattern bits d h⟩⟩]
  · have a := eitherCount e.draws (fun d => ¬Interior d) (MajorityPattern bits)
      (fun _ => True) (fun d _ => Classical.or_iff_not_imp_left.mpr
        (fun h => queryPattern bits d (Classical.byContradiction h)))
    rw [countFull _ _ (fun _ => trivial)] at a
    have := interiorCost e
    omega

#print axioms patternMass

end Layer.Direct.Witness
