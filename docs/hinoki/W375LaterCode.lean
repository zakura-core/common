/- Encode the common shortened space using the early rows and one lane of surviving coordinates. -/
import W375LaterFold
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option exponentiation.threshold 800

attribute [local irreducible] wide fixed msg novel coords dataSlots

def possible (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad) : List (Addr Data) :=
  bs.map Sum.inl ++ (activeData (shortened bits d r bs)).map Sum.inr

def residueOf : Addr Data → Fin 16
  | .inl i => laneOf i
  | .inr j => residue j.2

def slice (xs : List (Addr Data)) (l : Fin 16) :=
  xs.filter fun i => residueOf i == l

theorem wordResidue (k : Nat) (l : Fin 16) :
    residueOf (wordAt (16*k+l.val)) = l := by
  unfold wordAt loc
  split <;> apply Fin.ext <;> simp only [residueOf,laneOf,residue] <;> omega

theorem slicesTotal (xs : List (Addr Data)) :
    tally (List.finRange 16) (fun l => (slice xs l).length) = xs.length := by
  have step (a : Addr Data) (ys : List (Addr Data)) (ls : List (Fin 16)) :
      tally ls (fun l => (slice (a::ys) l).length) =
      tally ls (fun l => (slice ys l).length) + (ls.filter fun l => residueOf a == l).length := by
    induction ls with
    | nil => simp [tally]
    | cons l ls ih =>
      simp only [tally,List.map_cons,List.sum_cons,slice,List.filter_cons] at *
      split <;> simp_all only [List.length_cons] <;> omega
  induction xs with
  | nil => simp [tally,slice,Schedule.sumConst]
  | cons a xs ih =>
    rw [step,ih]
    have eq : ((List.finRange 16).filter fun l => residueOf a == l) = [residueOf a] := by
      have m : residueOf a ∈ (List.finRange 16).filter fun l => residueOf a == l := by simp
      have nd := List.Nodup.sublist (List.filter_sublist
        (p:=fun l : Fin 16 => residueOf a == l)) (List.nodup_finRange 16)
      have le := nd.length_le_of_subset (l₂:=[residueOf a]) (by
        intro l hl; simp only [List.mem_filter,beq_iff_eq] at hl; simp [hl.2])
      generalize (List.finRange 16).filter (fun l => residueOf a == l) = zs at *
      match zs with
      | [] => contradiction
      | [z] => simp at m; simp [m]
      | _::_::_ => simp at le
    rw [eq]; rfl

theorem outsideZero (bits : Nat → F) (d : Draws F) (r : Raw) (bs : List Pad)
    (f : Z F → F) (h : InRows (shortened bits d r bs) f)
    (i : Addr Data) (out : i ∉ possible bits d r bs) : f (unitVec i) = 0 := by
  apply h.2
  cases i with
  | inl j =>
    have ne : j ∉ bs := fun hj => out (List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
    exact shortenSilent _ _ _ (.inr ⟨.inl j,List.mem_filter.mpr
      ⟨memCoords _,_root_.decide_eq_true ne⟩,rfl⟩)
  | inr j =>
    intro q hq
    apply Classical.byContradiction
    intro nz
    exact out (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨dataMem _,List.any_eq_true.mpr ⟨q,hq,bne_iff_ne.mpr nz⟩⟩,rfl⟩))

theorem commonCode (bits : Nat → F) (d : Draws F) (good : Interior d) (r : Raw)
    (bs : List Pad) (l : Fin 16) (e : Experiment F) :
    (allDirections bits d r bs e.field).length ≤
      (2^128)^(546+(slice (possible bits d r bs) l).length) := by
  classical
  let fs := allDirections bits d r bs e.field
  let s := wide bits d (fun _ => 0)
  let xs := slice (possible bits d r bs) l
  have splitF (f : Z F → F) (m : f ∈ fs) :
      ∃ g, InRows (beforeSwitch s) g ∧ InRows (afterSwitch s) (fun z => f z + g z) := by
    have h := (familyRows _ _ _ _ _ _ m).1
    obtain ⟨g,u,hg,hu,eq⟩ := splitRows (beforeSwitch s) (afterSwitch s) f
      ⟨h.1,fun z hz => h.2 z (fun q hq => hz q ((switchOrder s _).mp hq))⟩
    exact ⟨g,hg,by rw [show (fun z => f z + g z) = u by funext z; rw [eq]; grind]; exact hu⟩
  let early := fun f => if h : f ∈ fs then Classical.choose (splitF f h) else fun _ => 0
  have spec (f) (h : f ∈ fs) :
      InRows (beforeSwitch s) (early f) ∧ InRows (afterSwitch s) (fun z => f z + early f z) := by
    simp only [early,dite_eq_left h]; exact Classical.choose_spec (splitF f h)
  let code := fun f => (early f,xs.map fun i => f (unitVec i))
  have nd : (fs.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (uniqueNodup _)
    intro f g hf hg ne eq
    have same : early f = early g := congrArg Prod.fst eq
    have a := (spec f hf).2
    have b := (spec g hg).2
    rw [same] at a
    let u := fun z => f z + g z
    have hu : InRows (afterSwitch s) u := by
      constructor
      · intro c x y; unfold u
        rw [((directionIff _ _ _ _ _ _).mp hf).1,((directionIff _ _ _ _ _ _).mp hg).1]; grind
      · intro z hz; have := a.2 z hz; have := b.2 z hz; unfold u; grind
    have zero := laneDetect bits d good l u hu (by
      intro k hk
      let i := wordAt (16*k+l.val)
      change f (unitVec i) + g (unitVec i) = 0
      by_cases hi : i ∈ possible bits d r bs
      · have mem : i ∈ xs := List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr (wordResidue k l)⟩
        have vals : xs.map (fun i => f (unitVec i)) = xs.map (fun i => g (unitVec i)) :=
          congrArg Prod.snd eq
        have val : f (unitVec i) = g (unitVec i) := List.map_inj_left.mp vals i mem
        grind
      · rw [outsideZero _ _ _ _ f ((directionIff _ _ _ _ _ _).mp hf) i hi,
          outsideZero _ _ _ _ g ((directionIff _ _ _ _ _ _).mp hg) i hi]; grind)
    apply ne; funext z; specialize zero z; unfold u at zero; grind
  have le := nd.length_le_of_subset (l₂ := Salted.pairs (forms e.field (beforeSwitch s))
      (fun _ => tapes e.field.elems xs.length)) (by
    intro t ht
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
    apply Salted.memPairs.mpr
    refine ⟨represented _ _ _ (spec f hf).1,?_⟩
    have m := allLists e.field.elems (xs.map fun i => f (unitVec i)) (fun _ _ => e.field.all _)
    rw [List.length_map] at m; exact m)
  rw [List.length_map,Salted.countPairs,formCount,tapeCount,e.size,earlyLength,← Nat.pow_add] at le
  exact le

#print axioms commonCode

end Layer.Direct.Witness
