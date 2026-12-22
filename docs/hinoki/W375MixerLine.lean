/- Vary the mixer scales with the placement and BEEP challenges fixed.
   Build after W375Marginal with Lean 4.36. The row list may contain
   dependencies. The correct criterion is preservation of an image. -/
import W375Marginal
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {I F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 800000

def Contains (qs : List I) (a b : MapTo I F) :=
  ∀ r, ∃ u, ∀ i ∈ qs, a u i = b r i

-- Distinct parameter values losing part of the image of a are charged to
-- independent linear functionals on the listed answers. Work through a
-- selector on the image, so repeated rows do not require separate pivots.
theorem lossOnLine (qs : List I) (a b : MapTo I F) (ha : LinearMap a)
    (hb : LinearMap b) (inc : Contains qs a b) (xs : List F) (nd : xs.Nodup)
    (bad : ∀ x ∈ xs, ¬Contains qs (pencil a b x) a) : xs.length ≤ qs.length := by
  classical
  obtain ⟨s,_,use,solve⟩ := eliminate a ha qs
  have lift (r : Pads F) (i : I) (hi : i ∈ qs) : a (s (b r)) i = b r i := by
    obtain ⟨u,hu⟩ := inc r
    -- The selector only reads the listed coordinates.
    rw [use (b r) (a u) (fun j hj => (hu j hj).symm),solve u i hi,hu i hi]
  have ex (x : F) : ∃ L : (I → F) → F, Uses qs L ∧
      (∀ k u v, L (axpy k u v) = k*L u + L v) ∧
      (x ∈ xs → (∀ r, L (pencil a b x r) = 0) ∧ ∃ r, L (a r) ≠ 0) := by
    by_cases h : x ∈ xs
    · apply Classical.byContradiction
      intro no
      apply bad x h
      intro r
      apply (imageCriterion _ _ (pencilLin ha hb x) _).2
      intro l use lin zero
      exact Classical.byContradiction (fun nz => no ⟨l,use,lin,fun _ => ⟨zero,r,nz⟩⟩)
    · exact ⟨fun _ => 0,fun _ _ _ => rfl,by intros; grind,by simp [h]⟩
  let L x := Classical.choose (ex x)
  have spec x := Classical.choose_spec (ex x)
  have onto := exceptional (I:=Pad) id (fun r => s (b r)) (fun y => ⟨y,rfl⟩)
    xs nd (fun x v => L x (a v)) (by
      intro x k u v; rw [ha]; exact (spec x).2.1 k _ _)
    (by
      intro x hx r
      have e : ∀ i ∈ qs, a (pencil id (fun v => s (b v)) x r) i = pencil a b x r i := by
        intro i hi
        rw [pencil,ha]; simp only [axpy,lift r i hi,pencil,id]
      exact ((spec x).1 _ _ e).trans (((spec x).2.2 hx).1 r))
    (fun x hx => ((spec x).2.2 hx).2)
  apply capacity (fun v x => L x v) _ xs nd qs
  · intro y
    obtain ⟨r,h⟩ := onto y
    refine ⟨fun i => if i ∈ qs then a r i else 0,?_,?_⟩
    · intro i hi; simp [hi]
    · intro x hx
      exact ((spec x).1 _ (a r) (fun i hi => by simp [hi])).trans (h x hx)
  · intro k u v; funext x; exact (spec x).2.1 k u v

abbrev Scales (F : Type) := Data → F

def setScales (p : Public Data F) (v : Scales F) :=
  { p with mixer := {p.mixer with scale := v} }

def line (u v : Scales F) (x : F) : Scales F :=
  fun i => u i + x*(u i + v i)

def diffMap (p : Public Data F) (v : Scales F) : MapTo (Q F) F :=
  fun r => axpy 1 (matrix p r) (matrix (setScales p v) r)

omit [IsCharP F 2] in
theorem diffLinear (p : Public Data F) (v : Scales F) : LinearMap (diffMap p v) := by
  intro k a b; funext q; unfold diffMap
  rw [matrixLinear p,matrixLinear (setScales p v)]
  unfold axpy; grind

theorem equation (p : Public Data F) (v : Scales F) (x : F) :
    matrix (setScales p (line p.mixer.scale v x)) = pencil (matrix p) (diffMap p v) x := by
  funext r q
  have e (i : Addr Data) :
      mix (setScales p (line p.mixer.scale v x)).mixer (fun _ => 0) r i =
        x * (1 * mix p.mixer (fun _ => 0) r i +
          mix (setScales p v).mixer (fun _ => 0) r i) + mix p.mixer (fun _ => 0) r i := by
    cases i <;> simp only [mix,setScales,line] <;> grind
  simp only [pencil,axpy,diffMap,matrix,noise]
  induction q.row with
  | nil => simp only [dot]; grind
  | cons a l ih => cases a; simp only [dot,e,ih]; grind

-- Changing any number of scales changes only the data part of a pad
-- image. The old mixer can reproduce that change using one correction.
theorem diffSignal (p : Public Data F) (v : Scales F) (r : Pads F) (q : Q F) :
    diffMap p v r q = signal p.mixer
      (fun i => (p.mixer.scale i + v i)*r (p.mixer.anchor i)) q.row := by
  simp only [diffMap,axpy,matrix,noise,signal,setScales]
  induction q.row with
  | nil => simp only [dot]; grind
  | cons a l ih =>
    obtain ⟨i,c⟩ := a
    cases i <;> simp only [dot,mix] <;> grind

variable [DecidableEq F]

theorem changeWithin (p : Public Data F) (s : Wide F) (v : Scales F)
    (ok : fixedOK p s = true) (rank : independent p s 0) :
    Contains (freeRows s 0) (matrix p) (diffMap p v) := by
  intro r
  let w := fun i => (p.mixer.scale i + v i)*r (p.mixer.anchor i)
  obtain ⟨a,ha,ma⟩ := correction p s 0 ok rank w
  obtain ⟨b,hb,mb⟩ := correction p s 0 ok rank (fun _ => 0)
  refine ⟨axpy 1 a b,?_⟩
  intro q hq
  have both : Holds (mix p.mixer w a) q ∧ Holds (mix p.mixer (fun _ => 0) b) q := by
    rcases List.mem_append.mp hq with h|h
    · exact ⟨ha _ h,hb _ h⟩
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨ma j,mb j⟩
  obtain ⟨h,k⟩ := both
  unfold Holds at h k
  rw [mixed] at h
  rw [matrixLinear p,diffSignal]
  change 1*noise p.mixer a q.row + noise p.mixer b q.row = signal p.mixer w q.row
  unfold noise at *; grind

theorem transfer (p t : Public Data F) (s : Wide F)
    (ok : fixedOK p s = true) (rank : independent p s 0)
    (inc : Contains (freeRows s 0) (matrix t) (matrix p)) :
    fixedOK t s = true ∧ independent t s 0 := by
  constructor
  · apply (checkExact t ⟨[],0⟩ _ ⟨fun _ => 0,rfl⟩).2
    intro w _
    obtain ⟨r,h,_⟩ := correction p s 0 ok rank w
    obtain ⟨u,hu⟩ := inc r
    refine ⟨u,?_⟩
    intro q hq
    have e := hu q (List.mem_append_left _ hq)
    have f := h q hq
    unfold Holds at f ⊢
    rw [mixed] at f ⊢
    unfold matrix at e
    rw [e]
    have same : signal t.mixer w q.row = signal p.mixer w q.row := by
      have eq : mix t.mixer w (fun _ => 0) = mix p.mixer w (fun _ => 0) := by
        funext i; cases i <;> simp only [mix] <;> grind
      unfold signal; rw [eq]
    rw [same]; exact f
  · intro y
    obtain ⟨r,h,k⟩ := rank y
    obtain ⟨u,hu⟩ := inc r
    exact ⟨u,fun q hq => (hu q (List.mem_append_left _ hq)).trans (h q hq),
      fun j => (hu _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))).trans (k j)⟩

theorem scaleLine (p : Public Data F) (bits : Nat → F) (d : Draws F) (v : Scales F)
    (ok : passes p bits d = true) (xs : List F) (nd : xs.Nodup)
    (fail : ∀ x ∈ xs, passes (setScales p (line p.mixer.scale v x)) bits d ≠ true) :
    xs.length ≤ 1264 := by
  let s := wide bits d (fun _ => 0)
  obtain ⟨h,k⟩ := reference p bits d ok (fun _ => 0)
  have bound := lossOnLine (freeRows s 0) (matrix p) (diffMap p v)
    (matrixLinear p) (diffLinear p v) (changeWithin p s v h k) xs nd (by
      intro x hx inc
      rw [← equation] at inc
      obtain ⟨a,b⟩ := transfer _ _ _ h k inc
      exact fail x hx (Bool.and_eq_true_iff.mpr ⟨a,(testExact _ _).2 b⟩))
  rw [freeRows,List.length_append,List.length_ofFn,(sizes s 0).1] at bound
  exact bound

#print axioms scaleLine
end Layer.RandomMixer
