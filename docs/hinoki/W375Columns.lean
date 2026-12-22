/- After W375MixerAverage. Give each pad a column supported on that
   pad and its assigned data. The coefficient of the pad itself can
   vanish. A simultaneous perturbation restores all nonzero scales. -/
import W375MixerAverage
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 900000

def anchor (r : Raw) := (visit (extendRaw r) (fun _ => (1 : Nat))).anchor

def columns (r : Raw) (c : Pad → Bool) (v : Scales F) (u : Pads F) : Z F
  | .inl i => if c i then u i else 0
  | .inr j => v j * u (anchor r j)

def answers (r : Raw) (c : Pad → Bool) (v : Scales F) : MapTo (Q F) F :=
  fun u q => dot (columns r c v u) q.row

omit [IsCharP F 2] [DecidableEq F] in
theorem answersLin (r : Raw) (c : Pad → Bool) (v : Scales F) : LinearMap (answers r c v) := by
  intro k u t
  funext q
  have h (i : Addr Data) : columns r c v (axpy k u t) i =
      k * columns r c v u i + columns r c v t i := by
    cases i <;> simp only [columns,axpy] <;> grind
  simp only [answers,axpy]
  induction q.row with
  | nil => simp only [dot]; grind
  | cons a l ih => cases a; simp only [dot,h,ih]; grind

-- A coordinate selection can use data unit vectors on distinct pads
-- and retain the remaining pad vectors. Linear combinations within
-- each group are also allowed.
def CoversRows (qs : List (Q F)) (a : MapTo (Q F) F) :=
  ∀ z : Z F, ∃ u, ∀ q ∈ qs, a u q = dot z q.row

def Covers (s : Wide F) := CoversRows (freeRows s 0)

def Moves (s : Wide F) :=
  ∀ y : Slot → F, ∃ z : Z F, (∀ q ∈ fixed s, dot z q.row = 0) ∧
    ∀ j, dot z (moving s 0 j).row = y j

def Grouped (s : Wide F) (r : Raw) :=
  ∃ c v, Covers s (answers r c v)

theorem restore (p : Public Data F) (r : Raw) (c : Pad → Bool) (v : Scales F)
    (qs : List (Q F)) (small : qs.length ≤ 1264) (e : Experiment F) (cov : CoversRows qs (answers r c v)) :
    ∃ w, Valid w ∧ CoversRows qs (matrix (placed p r w)) := by
  let a := answers r c v
  let b := answers r (fun i => !(c i)) (fun i => v i + 1)
  let xs := e.field.elems.filter (keep v (fun _ => 1))
  have sz : width ≤ xs.length := enough _ e.size _ _ (fun _ => by grind)
  obtain ⟨x,hx,inc⟩ : ∃ x ∈ xs, Contains qs (pencil a b x) a := by
    apply Classical.byContradiction
    intro no
    have h := lossOnLine qs a b (answersLin _ _ _) (answersLin _ _ _)
      (fun u => cov (columns r (fun i => !(c i)) (fun i => v i + 1) u)) xs
      (List.Nodup.sublist List.filter_sublist e.field.nd) (fun x hx hit => no ⟨x,hx,hit⟩)
    unfold width at sz
    omega
  obtain ⟨nz,good⟩ := (kept _ _ _).1 (List.mem_filter.mp hx).2
  let f := fun i => if c i then (1:F) else x
  have fnz (i : Pad) : f i ≠ 0 := by unfold f; split <;> grind
  let w := fun j => line v (fun _ => 1) x j * (f (anchor r j))⁻¹
  refine ⟨w,fun j => ?_,?_⟩
  · have := Field.inv_mul_cancel (fnz (anchor r j))
    have := good j
    unfold w; grind
  intro z
  obtain ⟨t,ht⟩ := cov z
  obtain ⟨u,hu⟩ := inc t
  let y := fun i => f i * u i
  refine ⟨y,fun q hq => Eq.trans ?_ ((hu q hq).trans (ht q hq))⟩
  have atAddr (i : Addr Data) : mix (placed p r w).mixer (fun _ => 0) y i =
      x * columns r (fun i => !(c i)) (fun i => v i + 1) u i + columns r c v u i := by
    cases i with
    | inl j => cases h : c j <;> simp [mix,y,f,columns,h] <;> grind
    | inr j =>
      change 0 + w j * y (anchor r j) = _
      have := Field.inv_mul_cancel (fnz (anchor r j))
      simp only [columns,w,y,line]; grind
  simp only [matrix,noise,pencil,axpy,a,b,answers]
  induction q.row with
  | nil => simp only [dot]; grind
  | cons t l ih => cases t; simp only [dot,atAddr,ih]; grind

theorem fromColumns (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (a : Accepted F) (r : Raw) (e : Experiment F)
    (m : Moves (wide bits d (fun _ => 0))) (g : Grouped (wide bits d (fun _ => 0)) r) :
    obstructed p bits a r d = false := by
  obtain ⟨c,v,h⟩ := g
  obtain ⟨w,hw,cov⟩ := restore p r c v (freeRows (wide bits d (fun _ => 0)) 0)
    (by rw [freeRows,List.length_append,List.length_ofFn,(sizes _ 0).1]; decide) e h
  simp only [obstructed,Bool.not_eq_false',List.any_eq_true]
  refine ⟨w,(a.support _).2 hw,Bool.and_eq_true_iff.mpr ⟨?_,(testExact _ _).2 ?_⟩⟩
  · apply (checkExact (placed p r w) _ _ ⟨fun _ => 0,rfl⟩).2
    intro x _
    obtain ⟨u,hu⟩ := cov (mix (placed p r w).mixer x (fun _ => 0))
    refine ⟨u,fun q hq => ?_⟩
    have eq := hu q (List.mem_append_left _ hq)
    have off : q.offset = 0 := by
      simp only [fixed,block,List.mem_append,List.mem_flatMap,List.mem_ofFn] at hq
      rcases hq with ((((((⟨i,rfl⟩|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩) <;> rfl
    unfold Holds
    rw [mixed,off]
    unfold matrix at eq
    unfold signal
    rw [eq]; grind
  · intro y
    obtain ⟨z,hz,hy⟩ := m y
    obtain ⟨u,hu⟩ := cov z
    exact ⟨u,fun q hq => (hu q (List.mem_append_left _ hq)).trans (hz q hq),
      fun j => (hu _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))).trans (hy j)⟩

theorem toColumns (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (a : Accepted F) (r : Raw) (ok : obstructed p bits a r d = false) :
    Moves (wide bits d (fun _ => 0)) ∧ Grouped (wide bits d (fun _ => 0)) r := by
  simp only [obstructed,Bool.not_eq_false',List.any_eq_true] at ok
  obtain ⟨w,_,hw⟩ := ok
  let t := placed p r w
  obtain ⟨h,k⟩ := reference t bits d hw (fun _ => 0)
  constructor
  · intro y
    obtain ⟨u,hu,hy⟩ := k y
    exact ⟨mix t.mixer (fun _ => 0) u,hu,hy⟩
  refine ⟨fun _ => true,w,?_⟩
  intro z
  let x := fun j => z (.inr j) + w j * z (.inl (anchor r j))
  obtain ⟨u,hf,hm⟩ := correction t _ 0 h k x
  obtain ⟨b,bf,bm⟩ := correction t _ 0 h k (fun _ => 0)
  let y := fun i => z (.inl i) + u i + b i
  have eq (i : Addr Data) : columns r (fun _ => true) w y i =
      z i + mix t.mixer x u i + mix t.mixer (fun _ => 0) b i := by
    cases i with
    | inl => simp [columns,y,mix]
    | inr j =>
      change w j * y (anchor r j) = z (.inr j) + (x j + w j * u (anchor r j)) +
        (0 + w j * b (anchor r j))
      unfold y x; grind
  have addRow (l : R F) : dot (columns r (fun _ => true) w y) l =
      dot z l + dot (mix t.mixer x u) l + dot (mix t.mixer (fun _ => 0) b) l := by
    induction l with
    | nil => simp only [dot]; grind
    | cons a l ih => cases a; simp only [dot,eq,ih]; grind
  refine ⟨y,fun q hq => ?_⟩
  have both : Holds (mix t.mixer x u) q ∧ Holds (mix t.mixer (fun _ => 0) b) q := by
    rcases List.mem_append.mp hq with f|m
    · exact ⟨hf q f,bf q f⟩
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
      exact ⟨hm j,bm j⟩
  unfold answers
  rw [addRow,both.1,both.2]; grind

theorem exactObstruction (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (a : Accepted F) (r : Raw) (e : Experiment F) :
    obstructed p bits a r d = false ↔
      Moves (wide bits d (fun _ => 0)) ∧ Grouped (wide bits d (fun _ => 0)) r :=
  ⟨toColumns p bits d a r,fun h => fromColumns p bits d a r e h.1 h.2⟩

#print axioms exactObstruction
end Layer.RandomMixer
