/- Only encode lanes with live data. Other pad values cannot change columns in these lanes. -/
import W375SilentLane
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] novel

def laneOf (i : Pad) : Fin 16 := ⟨i.val%16,by omega⟩

def lanePrefix (ls : List (Fin 16)) :=
  (Salted.pairs ls (fun _ => List.finRange 32)).map fun t =>
    padLane t.1 ⟨t.2.val,by omega⟩

theorem laneSize (ls : List (Fin 16)) : (lanePrefix ls).length = ls.length*32 := by
  rw [lanePrefix,List.length_map,Salted.countPairs,List.length_finRange]

theorem laneDistinct (ls : List (Fin 16)) (nd : ls.Nodup) : (lanePrefix ls).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (Salted.distinctPairs _ _ nd (List.nodup_finRange _))
  intro a b ne eq
  simp only [padLane,Fin.ext_iff] at eq
  exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def laneMask (ls : List (Fin 16)) (f : Z F → F) :=
  (lanePrefix ls).filter fun i => f (unitVec (.inl i)) != 0

def Tracks (bits : Nat → F) (ys : List F) (ls : List (Fin 16)) (f : Z F → F) :=
  Lin f ∧ LaneMoments bits ys f ∧ ∀ l, l ∈ ls ↔ LiveLane f l

theorem sameColumns (bits : Nat → F) (reg : RegularBasis bits) (ys : List F)
    (cap : ys.length ≤ 32) (ls : List (Fin 16)) (f g : Z F → F)
    (hf : Tracks bits ys ls f) (hg : Tracks bits ys ls g)
    (same : laneMask ls f = laneMask ls g)
    (eq : recordPads (laneMask ls f) f = recordPads (laneMask ls f) g)
    (p : Public Data F) (v : Scales F) (i : Pad) (hi : laneOf i ∈ ls) :
    f (column p v i) = g (column p v i) := by
  have words (l : Fin 16) (hl : l ∈ ls) (k : Nat) (hk : k < 4096) :
      valueAt f l k = valueAt g l k := by
    obtain ⟨T,ht,et⟩ := hf.2.1 l
    obtain ⟨S,hs,es⟩ := hg.2.1 l
    let U := fun u => T u + S u
    have hu : Moments ys U := by
      constructor
      · intro c u w; unfold U; rw [ht.lin,hs.lin]; grind
      · intro u h; unfold U; rw [ht.zero u h,hs.zero u h]; grind
    have zero (j : Nat) (hj : j < ys.length) : U (fun x => novel bits x 12 j) = 0 := by
      unfold U
      rw [← et _ (by omega),← es _ (by omega)]
      unfold valueAt
      rw [wordPad _ (by omega)]
      let a : Pad := ⟨16*j+l.val,by omega⟩
      have mem : a ∈ lanePrefix ls := List.mem_map.mpr
        ⟨(l,⟨j,by omega⟩),Salted.memPairs.mpr ⟨hl,List.mem_finRange _⟩,rfl⟩
      change f (unitVec (.inl a)) + g (unitVec (.inl a)) = 0
      by_cases yes : a ∈ laneMask ls f
      · have e := List.map_inj_left.mp eq a yes
        change f (unitVec (.inl a)) = g (unitVec (.inl a)) at e
        grind
      · have no := yes
        rw [same] at no
        simp only [laneMask,List.mem_filter,mem,true_and,bne_iff_ne,not_not] at yes no
        rw [yes,no]; grind
    have a := interpolate ys U hu (prefixMoments bits reg ys 12 (by decide) U hu
      ys.length (by omega) zero) (fun x => novel bits x 12 k)
    unfold U at a
    rw [et k hk,es k hk]; grind
  let u := fun z => f z + g z
  have lin : Lin u := by intro c x y; unfold u; rw [hf.1,hg.1]; grind
  have empty : ¬Loaded p u i := by
    rintro ⟨⟨b,t⟩,_,nz⟩
    let l := residue t
    let k := (b.val+8)*16+t.val/16
    have w : valueAt f l k = valueAt g l k := by
      by_cases m : l ∈ ls
      · exact words l m k (by unfold k; omega)
      · have z (a : Z F → F) (ha : Tracks bits ys ls a) : valueAt a l k = 0 :=
          Classical.byContradiction fun ne => m ((ha.2.2 l).mpr
            ⟨k,by unfold k; omega,by unfold k; omega,ne⟩)
        rw [z f hf,z g hg]
    unfold valueAt at w
    rw [show 16*k+l.val = (b.val+8)*256+t.val by unfold k l residue; simp only; omega,wordData] at w
    apply nz; unfold coeffAt u; rw [w]; grind
  have a := unloadedColumn p v u lin i empty
  have b := words (laneOf i) hi (i.val/16) (by omega)
  unfold valueAt at b
  rw [show 16*(i.val/16)+(laneOf i).val = i.val by simp only [laneOf]; omega,
    wordPad _ i.isLt] at b
  unfold u at a
  rw [b] at a; grind

#print axioms sameColumns

end Layer.Direct.Witness
