/- Lane restrictions of actual functionals on the 65536 input words. -/
import W375MomentBlocks
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def wordAt (n : Nat) : Addr Data :=
  loc ⟨n/256%256,by omega⟩ ⟨n%256,by omega⟩

theorem wordPad (n : Nat) (hn : n < 2048) :
    wordAt n = .inl ⟨n,hn⟩ := by
  simp only [wordAt,loc,dite_eq_left (show n/256%256 < 8 by omega)]
  congr 1; apply Fin.ext; simp only; omega

theorem wordData (b : DataBlock) (t : Lane) :
    wordAt ((b.val+8)*256+t.val) = .inr (b,t) := by
  simp only [wordAt,loc,dite_eq_right (show ¬((b.val+8)*256+t.val)/256%256 < 8 by omega)]
  simp [Prod.ext_iff,Fin.ext_iff]; omega

theorem wordEq (m n : Nat) (hm : m < 65536) (hn : n < 65536) (e : wordAt m = wordAt n) :
    m = n := by
  simp only [wordAt,loc] at e
  split at e <;> split at e <;> simp [Prod.ext_iff,Fin.ext_iff] at e <;> omega

def valueAt (f : Z F → F) (l : Fin 16) (k : Nat) :=
  f (unitVec (wordAt (16*k+l.val)))

def LaneMoments (bits : Nat → F) (xs : List F) (f : Z F → F) :=
  ∀ l : Fin 16, ∃ T, Moments xs T ∧
    ∀ k < 4096, valueAt f l k = T (fun x => novel bits x 12 k)

omit [DecidableEq F] in
theorem inLaneSpan (bits : Nat → F) (xs : List F) (qs : List (Q F))
    (rows : ∀ q ∈ qs, LaneMoments bits xs (fun z => dot z q.row))
    (f : Z F → F) (hf : InRows qs f) : LaneMoments bits xs f := by
  induction qs generalizing f with
  | nil =>
    intro l
    refine ⟨fun _ => 0,⟨?_,fun _ _ => rfl⟩,?_⟩
    · intro k u v; grind
    · intro k _; exact hf.2 _ (by intro q hq; cases hq)
  | cons q qs ih =>
    obtain ⟨a,ha⟩ := splitHead q qs f hf
    let g := fun z => a * dot z q.row + f z
    have sub : InRows qs g := by
      constructor
      · intro k x y; unfold g; rw [dotAdd,hf.1]; grind
      · intro z hz; unfold g; rw [ha z hz]; grind
    intro l
    obtain ⟨U,hu,eu⟩ := rows q (by simp) l
    obtain ⟨T,ht,et⟩ := ih (fun r hr => rows r (by simp [hr])) g sub l
    refine ⟨fun w => a * U w + T w,⟨?_,?_⟩,?_⟩
    · intro k u v; rw [hu.lin,ht.lin]; grind
    · intro u h; rw [hu.zero u h,ht.zero u h]; grind
    · intro k hk; simp only; rw [← eu k hk,← et k hk]; unfold valueAt g; grind

omit [DecidableEq F] in
theorem prefixDetermines (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 39) (f : Z F → F) (lin : Lin f)
    (traceF : LaneMoments bits xs f)
    (zero : ∀ i : Pad, i.val < 16*xs.length → f (unitVec (.inl i)) = 0) : ∀ z, f z = 0 := by
  have word (n : Nat) (hn : n < 65536) : f (unitVec (wordAt n)) = 0 := by
    let l : Fin 16 := ⟨n%16,by omega⟩
    obtain ⟨T,h,eq⟩ := traceF l
    have a (i : Nat) (hi : i < xs.length) : T (fun x => novel bits x 12 i) = 0 := by
      rw [← eq _ (by omega)]
      unfold valueAt
      rw [wordPad _ (by omega)]
      exact zero _ (by simp only; omega)
    have power := prefixMoments bits reg xs 12 (by decide) T h xs.length (by omega) a
    have kill := interpolate xs T h power (fun x => novel bits x 12 (n/16))
    have e := eq (n/16) (by omega)
    unfold valueAt at e
    rw [show 16*(n/16)+l.val = n by unfold l; simp only; omega] at e
    exact e.trans kill
  intro z
  apply zeroOnBasis coords f lin _ z (fun i hi => (hi (memCoords i)).elim)
  intro i
  cases i with
  | inl i =>
    have e := word i.val (by omega)
    rw [wordPad _ i.isLt] at e
    exact e
  | inr j =>
    obtain ⟨b,t⟩ := j
    rw [← wordData b t]
    exact word _ (by omega)

#print axioms prefixDetermines

end Layer.Direct.Witness
