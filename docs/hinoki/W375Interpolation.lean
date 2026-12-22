/- Build after W375Coverage. A system affine in one field parameter
   can lose solvability at most once per varying equation if it has
   more solutions at distinct parameters than varying equations. -/
import W375Coverage
namespace Layer.Direct
open Lean.Grind Joint Coverage
variable {F I : Type} [Field F] [IsCharP F 2]

private theorem apart {x y : F} (h : x ≠ y) : x+y ≠ 0 := by
  intro e; apply h; grind

private theorem reduceEntry (t x y z a b c : F) (hz : z ≠ y)
    (ha : (t+z)*a = c) (hb : (t+y)*b = c) :
    (t+z)*((z+y)⁻¹*((z+x)*a+(y+x)*b)) = (t+x)*b := by
  have h := Field.inv_mul_cancel (apart hz)
  have e : (t+z)*((z+x)*a+(y+x)*b) = (z+y)*((t+x)*b) := by grind
  grind

-- Eliminate the first row and column of a scaled Cauchy matrix.
-- Keep all new vectors in the subspace already reached.
private theorem interpolate (xs ys : List F) (nx : xs.Nodup) (ny : ys.Nodup)
    (len : xs.length ≤ ys.length) (dis : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y)
    (L : F → (I → F) → F) (lin : ∀ x k u v, L x (axpy k u v) = k*L x u + L x v)
    (c : F → F) (nz : ∀ x ∈ xs, c x ≠ 0)
    (v : F → I → F) (eq : ∀ x ∈ xs, ∀ y ∈ ys, (x+y)*L x (v y) = c x)
    (P : (I → F) → Prop) (zero : P (fun _ => 0))
    (closed : ∀ k a b, P a → P b → P (axpy k a b)) (mem : ∀ y ∈ ys, P (v y))
    (w : F → F) : ∃ u, P u ∧ ∀ x ∈ xs, L x u = w x := by
  induction xs generalizing ys c v P w with
  | nil => exact ⟨_,zero,by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nx
      obtain ⟨new,dist⟩ := List.nodup_cons.mp ny
      have vy := mem y (by simp)
      have col (t) (ht : t ∈ x::xs) : L t (v y) ≠ 0 := by
        intro h; apply nz t ht; rw [← eq t ht y (by simp),h]; grind
      have lz (t) : L t (fun _ => 0) = 0 := by
        let o : I → F := fun _ => 0
        have h : axpy 1 o o = o := by funext i; unfold axpy o; grind
        have a := lin t 1 o o
        rw [h] at a; change L t o = 0; grind
      let col' := fun z => axpy (z+y)⁻¹
        (axpy (z+x) (v z) (axpy (y+x) (v y) (fun _ => 0))) (fun _ => 0)
      have entry (t) (ht : t ∈ x::xs) (z) (hz : z ∈ ys) :
          (t+z)*L t (col' z) = (t+x)*L t (v y) := by
        simp only [col',lin,lz,show ∀ a : F, a+0=a by intros; grind]
        exact reduceEntry t x y z _ _ (c t)
          (fun e => new (e ▸ hz)) (eq t ht z (by simp [hz])) (eq t ht y (by simp))
      let k := w x * (L x (v y))⁻¹
      obtain ⟨u,⟨pu,lu⟩,hit⟩ := ih ys nd dist (by simpa using len)
        (fun t ht z hz => dis t (by simp [ht]) z (by simp [hz]))
        (fun t => (t+x)*L t (v y))
        (fun t ht => by
          have h := Field.inv_mul_cancel (apart (show t ≠ x from fun e => fresh (e ▸ ht)))
          have l := col t (by simp [ht])
          grind)
        col' (fun t ht => entry t (by simp [ht]))
        (fun a => P a ∧ L x a = 0) ⟨zero,lz x⟩
        (fun a b d hb hd => ⟨closed _ _ _ hb.1 hd.1,by rw [lin,hb.2,hd.2]; grind⟩)
        (fun z hz => ⟨closed _ _ _ (closed _ _ _ (mem z (by simp [hz]))
          (closed _ _ _ vy zero)) zero,by
            have h := entry x (by simp) z hz
            have inv := Field.inv_mul_cancel (apart (dis x (by simp) z (by simp [hz])))
            grind⟩)
        (fun t => w t + k*L t (v y))
      refine ⟨_,closed k _ _ vy pu,?_⟩
      intro t ht; rw [lin]
      rcases List.mem_cons.mp ht with rfl|ht
      · rw [lu]; unfold k; have := Field.inv_mul_cancel (col t (by simp)); grind
      · rw [hit t ht]; grind

-- At each failed parameter a linear functional separates the required
-- correction from the attainable image. At a successful parameter y
-- it sees the slope of the corrected equations scaled by x+y.
theorem limit (xs ys : List F) (nx : xs.Nodup) (ny : ys.Nodup)
    (len : xs.length ≤ ys.length) (dis : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y)
    (is : List I) (all : ∀ i, i ∈ is) (v : F → I → F)
    (sep : ∀ x ∈ xs, ∃ L : (I → F) → F, ∃ c : F, c ≠ 0 ∧
      (∀ k u w, L (axpy k u w) = k*L u + L w) ∧
      ∀ y ∈ ys, (x+y)*L (v y) = c) :
    xs.length ≤ is.length := by
  classical
  have ex (x : F) : ∃ L : (I → F) → F, ∃ c : F,
      (∀ k u w, L (axpy k u w) = k*L u + L w) ∧
      (x ∈ xs → c ≠ 0 ∧ ∀ y ∈ ys, (x+y)*L (v y) = c) := by
    by_cases h : x ∈ xs
    · obtain ⟨l,c,a,b,d⟩ := sep x h
      exact ⟨l,c,b,fun _ => ⟨a,d⟩⟩
    exact ⟨fun _ => 0,0,by intros; grind,by simp [h]⟩
  let L x := Classical.choose (ex x)
  let c x := Classical.choose (Classical.choose_spec (ex x))
  have spec x := Classical.choose_spec (Classical.choose_spec (ex x))
  apply capacity (fun u x => L x u) _ xs nx is
  · intro w
    obtain ⟨u,_,h⟩ := interpolate xs ys nx ny len dis L (fun x => (spec x).1)
      c (fun x hx => ((spec x).2 hx).1) v (fun x hx => ((spec x).2 hx).2)
      (fun _ => True) trivial (by simp) (by simp) w
    exact ⟨u,fun i hi => False.elim (hi (all i)),h⟩
  · intro k u w; funext x; exact (spec x).1 k u w

#print axioms limit
end Layer.Direct
