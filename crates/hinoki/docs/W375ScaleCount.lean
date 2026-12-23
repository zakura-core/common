/- Uniform accepted scale vectors. Count on affine lines without
   replacing the nonzero distribution by uniform field elements.
   Check after W375MixerLine. -/
import W375MixerLine
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def Valid (v : Scales F) := ∀ i, v i ≠ 0

structure Accepted (F : Type) [Field F] where
  values : List (Scales F)
  unique : values.Nodup
  support : ∀ v, v ∈ values ↔ Valid v

-- At most one scalar at each location makes a line through a valid
-- vector v (the point at parameter one) leave the accepted domain.
omit [DecidableEq F] in
theorem single (u v : Scales F) (hv : Valid v) (i : Data) (x y : F)
    (hx : line u v x i = 0) (hy : line u v y i = 0) : x = y := by
  unfold line at *
  have h := hv i
  have nz : u i + v i ≠ 0 := by intro e; grind
  have := Field.inv_mul_cancel nz
  grind

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem atMostOne {A : Type} (s : List A) (nd : s.Nodup) (p : A → Bool)
    (one : ∀ x y, p x = true → p y = true → x = y) : hits s p ≤ 1 := by
  have d := List.Nodup.sublist (List.filter_sublist (p:=p)) nd
  unfold hits
  have h : ∀ x ∈ s.filter p, p x = true := fun _ hx => (List.mem_filter.mp hx).2
  generalize s.filter p = l at *
  match l with
  | [] => simp
  | [_] => simp
  | x::y::ys =>
    have ne := (List.nodup_cons.mp d).1
    exact (ne (List.mem_cons.mpr (Or.inl (one x y (h x (by simp)) (h y (by simp)))))).elim

def keep (u v : Scales F) (x : F) :=
  x != 0 && dataSlots.all (fun i => line u v x i != 0)

omit [IsCharP F 2] in
theorem kept (u v : Scales F) (x : F) : keep u v x = true ↔ x ≠ 0 ∧ Valid (line u v x) := by
  simp only [keep,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Valid]
  exact ⟨fun h => ⟨h.1,fun i => h.2 i (dataMem i)⟩,fun h => ⟨h.1,fun i _ => h.2 i⟩⟩

def width := 2^128 - 63489

theorem enough (a : Alphabet F) (size : a.elems.length = 2^128)
    (u v : Scales F) (hv : Valid v) : width ≤ (a.elems.filter (keep u v)).length := by
  let check := fun x i => line u v x i != 0
  have h := Salted.unionCount dataSlots a.elems check 1 1 (by
    intro i
    rw [Nat.one_mul]
    apply atMostOne _ a.nd
    intro x y hx hy
    simp only [check,Bool.not_eq_true',bne_eq_false_iff_eq] at hx hy
    exact single u v hv i x y hx hy)
  have n : dataSlots.length = 63488 := by
    simp only [dataSlots,List.length_flatMap,List.length_map,List.length_finRange,sumConst]
  rw [n,Nat.one_mul,Nat.mul_one] at h
  have z := atMostOne a.elems a.nd (fun x => !(x != 0)) (by
    intro x y hx hy
    simp at hx hy; exact hx.trans hy.symm)
  have b (l : List F) (p q : F → Bool) :
      hits l (fun x => !(p x && q x)) ≤ hits l (fun x => !(p x)) + hits l (fun x => !(q x)) := by
    induction l with
    | nil => simp [hits]
    | cons x l ih =>
      cases h₀ : p x <;> cases h₁ : q x <;> simp [hits,h₀,h₁] at ih ⊢ <;> omega
  have e := (List.filter_append_perm (keep u v) a.elems).length_eq
  rw [List.length_append] at e
  have t := b a.elems (fun x => x != 0) (fun x => dataSlots.all (check x))
  unfold keep at e ⊢
  unfold check at h t
  unfold hits at t h z
  unfold width
  omega

omit [DecidableEq F] in
theorem invertLine (u v : Scales F) (x : F) (hx : x ≠ 0) :
    line u (line u v x) x⁻¹ = v := by
  funext i; unfold line
  have := Field.inv_mul_cancel hx
  grind

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem minPairs {A B : Type} (as : List A) (bs : A → List B) (k : Nat)
    (h : ∀ a ∈ as, k ≤ (bs a).length) :
    as.length*k ≤ (Salted.pairs as bs).length := by
  induction as with
  | nil => simp [Salted.pairs]
  | cons a l ih =>
    have one := h a (by simp)
    have two := ih (fun x hx => h x (by simp [hx]))
    simp only [Salted.pairs,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul] at two ⊢
    omega

-- Each failing endpoint has at least width valid partners, and a fixed
-- partner has at most n inverse parameters. Neither the base nor
-- intermediate points outside the accepted domain are sampled by Rust.
theorem sweep (a : Alphabet F) (size : a.elems.length = 2^128) (s : Accepted F)
    (u : Scales F → Scales F) (bad flag : Scales F → Bool) (n : Nat)
    (stable : ∀ v x, u (line (u v) v x) = u v)
    (need : ∀ v x, bad v = true → flag (line (u v) v x) = true)
    (bound : ∀ v, (a.elems.filter (fun x => bad (line (u v) v x))).length ≤ n) :
    hits s.values bad * width ≤ hits s.values flag * n := by
  let src := Salted.pairs (s.values.filter bad) (fun v => a.elems.filter (keep (u v) v))
  let dst := Salted.pairs (s.values.filter flag) (fun v => a.elems.filter fun x => bad (line (u v) v x))
  let f := fun t : Scales F × F => (line (u t.1) t.1 t.2,t.2⁻¹)
  have lo : (s.values.filter bad).length * width ≤ src.length := by
    apply minPairs
    intro v hv
    exact enough a size (u v) v ((s.support v).1 (List.mem_filter.mp hv).1)
  have hi : dst.length ≤ (s.values.filter flag).length * n := by
    apply Salted.limitPairs
    exact bound
  have prop (v : Scales F) (x : F) (h : (v,x) ∈ src) :
      f (v,x) ∈ dst ∧ f (f (v,x)) = (v,x) := by
    obtain ⟨h₀,h₁⟩ := Salted.memPairs.mp h
    obtain ⟨nz,valid⟩ := (kept (u v) v x).1 (List.mem_filter.mp h₁).2
    have inv := invertLine (u v) v x nz
    have st := stable v x
    have mark := need v x (List.mem_filter.mp h₀).2
    constructor
    · apply Salted.memPairs.mpr
      refine ⟨List.mem_filter.mpr ⟨(s.support _).2 valid,mark⟩,List.mem_filter.mpr ⟨a.all _,?_⟩⟩
      rw [st,inv]; exact (List.mem_filter.mp h₀).2
    · simp only [f,st,inv,Field.inv_inv]
  have nd : src.Nodup := by
    have base := Salted.distinctPairs _ _ (List.Nodup.sublist
      (List.filter_sublist (p:=bad)) s.unique) a.nd
    have e : (Salted.pairs (s.values.filter bad) (fun _ => a.elems)).filter
        (fun t => keep (u t.1) t.1 t.2) = src := by
      simp only [Salted.pairs,src,List.filter_flatMap,List.filter_map,Function.comp_def]
    rw [← e]
    exact List.Nodup.sublist List.filter_sublist base
  have inj : (src.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨v,x⟩ ⟨w,y⟩ hv hw ne eq
    exact ne (((prop v x hv).2.symm.trans (congrArg f eq)).trans (prop w y hw).2)
  have sub : src.map f ⊆ dst := by
    intro t ht
    obtain ⟨⟨v,x⟩,h,rfl⟩ := List.mem_map.mp ht
    exact (prop v x h).1
  have mid := inj.length_le_of_subset sub
  rw [List.length_map] at mid
  exact Nat.le_trans lo (Nat.le_trans mid hi)

theorem scaleBound (a : Alphabet F) (size : a.elems.length = 2^128) (s : Accepted F)
    (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (ok : passes p bits d = true) :
    hits s.values (fun v => !(passes (setScales p v) bits d)) * width ≤ s.values.length * 1264 := by
  let u := p.mixer.scale
  let bad := fun v => !(passes (setScales p v) bits d)
  have h := sweep a size s (fun _ => u) bad (fun _ => true) 1264
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by
      intro v
      apply scaleLine p bits d v ok _ (List.Nodup.sublist List.filter_sublist a.nd)
      intro x hx
      have hx := (List.mem_filter.mp hx).2
      simpa only [bad,u,Bool.not_eq_true',Bool.not_eq_true] using hx)
  have all : hits s.values (fun _ => true) = s.values.length :=
    congrArg List.length (List.filter_eq_self.mpr (fun _ _ => rfl))
  rw [all] at h
  exact h

#print axioms scaleBound
end Layer.RandomMixer
