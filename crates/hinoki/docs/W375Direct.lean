/- Build after W375Interpolation and W375MixerHiding. Solve only for the
   difference of the two payloads, using one pad vector across all rows. -/
import W375Interpolation
import W375MixerHiding
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2]

def response (s : Wide F) (z : Z F) (x : F) (j : Slot) :=
  dot z (moving s x j).row

def slope (s : Wide F) (z : Z F) (j : Slot) :=
  dot z (rows (if isQuad j then quadratic else constant)
    ((s.cells (roundOf j)).map direction))

def Solves (s : Wide F) (z : Z F) (x : F) :=
  (∀ q ∈ fixed s, dot z q.row = 0) ∧ ∀ j, response s z x j = 0

def Can (p : Public Data F) (s : Wide F) (a : Data → F) (x : F) :=
  ∃ r, Solves s (mix p.mixer a r) x

theorem changePoint (s : Wide F) (z : Z F) (x y : F) (h : Solves s z y) :
    response s z x = axpy (x+y) (slope s z) (fun _ => 0) := by
  funext j
  have form (t : F) : response s z t j = t * slope s z j + response s z 0 j :=
    affine z (s.cells (roundOf j)) t (if isQuad j then quadratic else constant)
      (by split <;> simp)
  have := form y
  rw [h.2 j] at this
  rw [form x]; unfold axpy; grind

theorem separate (p : Public Data F) (s : Wide F) (a : Data → F) (x : F)
    (fail : ¬Can p s a x) (u : Pads F)
    (ok : ∀ q ∈ fixed s, dot (mix p.mixer a u) q.row = 0) :
    ∃ L : (Slot → F) → F, ∃ c : F, c ≠ 0 ∧
      (∀ k v w, L (axpy k v w) = k*L v + L w) ∧
      ∀ y r, Solves s (mix p.mixer a r) y → (x+y)*L (slope s (mix p.mixer a r)) = c := by
  obtain ⟨k,lin,silent,idk⟩ := project p s
  let b := response s (mix p.mixer a u) x
  have no : ¬Compatible (List.finRange 15) (action p s k x) b := by
    intro h
    obtain ⟨r,hr⟩ := (imageCriterion _ _ (actionLin p s k lin x) _).2 h
    apply fail
    refine ⟨add u (k r),?_,?_⟩
    · intro q hq
      have e := ok q hq
      rw [mixed] at e
      have f : noise p.mixer (k r) q.row = 0 := silent r q hq
      rw [Joint.split,e,f]; grind
    · intro j
      have e : noise p.mixer (k r) (moving s x j).row =
          dot (mix p.mixer a u) (moving s x j).row := hr j (List.mem_finRange j)
      unfold response; rw [Joint.split,e,mixed]; grind
  unfold Compatible at no
  apply Classical.byContradiction
  intro absent
  apply no
  intro L _ hl kill
  apply Classical.byContradiction
  intro nz
  apply absent
  refine ⟨L,L b,nz,hl,?_⟩
  intro y r h
  have sum (q : Q F) : matrix p (add u r) q =
      dot (mix p.mixer a u) q.row + dot (mix p.mixer a r) q.row := by
    rw [show add u r = axpy (1:F) u r by funext i; unfold axpy add; grind,
      matrixLinear p,mixed,mixed]
    unfold axpy matrix; grind
  have quiet : Quiet p s (add u r) := by
    intro q hq
    rw [sum,ok q hq,h.1 q hq]; grind
  have eq : action p s k x (add u r) = axpy 1 b (response s (mix p.mixer a r) x) := by
    funext j
    unfold action
    rw [idk _ quiet,sum]
    simp only [b,response,axpy]; grind
  have e := kill (add u r)
  rw [eq,hl,changePoint s _ x y h,hl] at e
  have l := hl 1 (fun _ => 0) (fun _ => 0)
  rw [show axpy (1:F) (fun _ : Slot => 0) (fun _ => 0) = fun _ => 0 by
    funext i; unfold axpy; grind] at l
  grind

theorem fewFailures (p : Public Data F) (s : Wide F) (a : Data → F)
    (xs ys : List F) (nx : xs.Nodup) (ny : ys.Nodup)
    (bad : ∀ x ∈ xs, ¬Can p s a x) (good : ∀ y ∈ ys, Can p s a y)
    (many : 16 ≤ ys.length) : xs.length ≤ 15 := by
  classical
  have ex (y : F) : ∃ r, y ∈ ys → Solves s (mix p.mixer a r) y := by
    by_cases hy : y ∈ ys
    · obtain ⟨r,h⟩ := good y hy
      exact ⟨r,fun _ => h⟩
    exact ⟨fun _ => 0,by simp [hy]⟩
  let v y := Classical.choose (ex y)
  have spec y := Classical.choose_spec (ex y)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil ys (show ys ≠ [] by intro e; simp [e] at many)
  have h := limit (xs.take 16) ys nx.take ny
    (by rw [List.length_take]; omega)
    (fun x hx t ht e => bad x (List.mem_of_mem_take hx) (e.symm ▸ good t ht))
    (List.finRange 15) List.mem_finRange (fun t => slope s (mix p.mixer a (v t))) (by
      intro x hx
      obtain ⟨L,c,nz,lin,eq⟩ := separate p s a x (bad x (List.mem_of_mem_take hx))
        (v y) (spec y hy).1
      exact ⟨L,c,nz,lin,fun t ht => eq t (v t) (spec t ht)⟩)
  rw [List.length_take,List.length_finRange] at h
  omega

#print axioms fewFailures
end Layer.Direct
