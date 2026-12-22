/- Build after W375BatchRank. Count jointly over the two pin weights,
   44 DEEP weights and 33 switch additions. Multipliers of carried
   claims are held fixed, including when they vanish. -/
import W375BatchRank
import W375ShuffleCount
namespace Layer.BatchLine
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def possible (bits : Nat → F) (d : Draws F) :=
  ∃ u, independentAt bits (along d u 0)

open scoped Classical in
noncomputable def chooseBatch (p : Draws F → Prop) (fallback : Draws F) :=
  if h : ∃ u, p u then Classical.choose h else fallback

noncomputable def center (bits : Nat → F) (d : Draws F) :=
  chooseBatch (fun u => independentAt bits (along d u 0)) d

omit [IsCharP F 2] in
theorem centerGood (bits : Nat → F) (d : Draws F) (h : possible bits d) :
    independentAt bits (along d (center bits d) 0) := by
  unfold center chooseBatch
  unfold possible at h
  simp only [dite_eq_left h]
  exact Classical.choose_spec h

omit [IsCharP F 2] in
theorem centerSame (bits : Nat → F) (d : Draws F) (h : possible bits d) (u : Draws F) (x : F) :
    center bits (along d u x) = center bits d := by
  have eq : (fun v => independentAt bits (along (along d u x) v 0)) =
      (fun v => independentAt bits (along d v 0)) := by funext v; rw [stable]
  unfold center
  rw [eq]
  unfold possible at h
  simp only [chooseBatch,dite_eq_left h]

def lost (bits : Nat → F) (d : Draws F) := possible bits d ∧ ¬independentAt bits d

theorem batchLoss (bits : Nat → F) (e : Experiment F) :
    (2^128-1) * count e.draws (lost bits) ≤ 15 * count e.draws (possible bits) := by
  classical
  let bad := e.draws.filter fun d => decide (lost bits d)
  let live := e.draws.filter fun d => decide (possible bits d)
  let nz := e.field.elems.filter (fun x => x != 0)
  have size : 2^128-1 ≤ nz.length := by
    have h := (List.filter_append_perm (fun x : F => x != 0) e.field.elems).length_eq
    rw [List.length_append,e.size] at h
    have one := RandomMixer.atMostOne e.field.elems e.field.nd (fun x => !(x != 0)) (by
      intro x y hx hy; simp at hx hy; exact hx.trans hy.symm)
    unfold hits at one
    unfold nz
    omega
  let src := Salted.pairs bad (fun _ => nz)
  let step := fun d => along d (center bits d)
  let dst := Salted.pairs live fun d =>
    e.field.elems.filter fun x => decide (¬independentAt bits (step d x))
  let send := fun t : Draws F × F => (step t.1 t.2,t.2⁻¹)
  have prop (d : Draws F) (x : F) (h : (d,x) ∈ src) :
      send (d,x) ∈ dst ∧ send (send (d,x)) = (d,x) := by
    obtain ⟨hd,hx⟩ := Salted.memPairs.mp h
    have loss : lost bits d := of_decide_eq_true (List.mem_filter.mp hd).2
    have ne := bne_iff_ne.mp (List.mem_filter.mp hx).2
    have inv : step (step d x) x⁻¹ = d := by
      unfold step
      rw [centerSame bits d loss.1,undo d _ _ ne]
    have ok : possible bits (step d x) := by
      refine ⟨center bits d,?_⟩
      unfold step
      rw [stable]; exact centerGood bits d loss.1
    constructor
    · apply Salted.memPairs.mpr
      refine ⟨List.mem_filter.mpr ⟨e.exhaustive _,decide_eq_true ok⟩,
        List.mem_filter.mpr ⟨e.field.all _,?_⟩⟩
      rw [inv]; exact decide_eq_true loss.2
    · simp only [send,inv,Field.inv_inv]
  have nd := Salted.distinctPairs bad nz (List.Nodup.sublist List.filter_sublist e.distinct)
    (List.Nodup.sublist List.filter_sublist e.field.nd)
  have inj : (src.map send).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨d,x⟩ ⟨t,y⟩ hd ht ne eq
    exact ne (((prop d x hd).2.symm.trans (congrArg send eq)).trans (prop t y ht).2)
  have sub : src.map send ⊆ dst := by
    intro t ht
    obtain ⟨⟨d,x⟩,h,rfl⟩ := List.mem_map.mp ht
    exact (prop d x h).1
  have bound := inj.length_le_of_subset sub
  rw [List.length_map,Salted.countPairs] at bound
  have cap (l : List (Draws F)) (hl : ∀ d ∈ l, possible bits d) :
      (Salted.pairs l fun d => e.field.elems.filter fun x =>
        decide (¬independentAt bits (step d x))).length ≤ l.length*15 := by
    induction l with
    | nil => simp [Salted.pairs]
    | cons d l ih =>
      have prev := ih (fun t h => hl t (by simp [h]))
      have b := lineLoss bits d _ (centerGood bits d (hl d (by simp)))
        (e.field.elems.filter fun x => decide (¬independentAt bits (step d x)))
        (List.Nodup.sublist List.filter_sublist e.field.nd)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      simp only [Salted.pairs,List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,Nat.succ_mul] at prev ⊢
      omega
  have hi : dst.length ≤ live.length*15 :=
    cap live (fun d h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [Nat.mul_comm,Nat.mul_comm 15]
  exact Nat.le_trans (Nat.mul_le_mul_left bad.length size) (Nat.le_trans bound hi)

#print axioms batchLoss
end Layer.BatchLine
