/- After W375NeutralPair. Use an existing response if possible. Only
   the pairs used to create a new response need an untouched anchor. -/
import W375NeutralPair
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- For deletion, any desired answers can be represented with zero in
-- the reserved pad position before imposing the mixer equations.
def Bypass (ban : List Pad) (qs : List (Q F)) :=
  ∀ z : Z F, ∃ y : Z F, (∀ i ∈ ban, y (.inl i) = 0) ∧
    ∀ q ∈ qs, dot y q.row = dot z q.row

omit [DecidableEq F] in
theorem padGap (p : Public Data F) (v : Scales F) (ban : List Pad)
    (qs : List (Q F)) (q : Q F) (byPass : Bypass ban (q::qs)) (f : Z F → F)
    (lin : Lin f) (eq : ∀ z, Silent qs z → f z = dot z q.row)
    (data : ∀ j, coeffAt f j = 0)
    (miss : ∀ i, i ∉ ban → f (column p v i) = 0) (z : Z F) : f z = 0 := by
  obtain ⟨y,hy,ans⟩ := byPass z
  have he : f (axpy 1 y z) = 0 := by
    rw [eq,dotAdd,ans q (by simp)]; grind
    intro t ht; rw [dotAdd,ans t (by simp [ht])]; grind
  have zero : f y = 0 := by
    let l := fun r : Pads F => mix (setScales p v).mixer (fun _ => 0) r
    rw [onlyPads f lin data y (l (fun i => y (.inl i))) (fun _ => rfl)]
    let drop := fun r : Pads F => fun i => if i ∈ ban then 0 else r i
    have keep : drop (fun i => y (.inl i)) = fun i => y (.inl i) := by
      funext i; unfold drop; split
      next h => exact (hy i h).symm
      next => rfl
    rw [← keep]
    apply zeroOnBasis (List.finRange 2048) (fun r => f (l (drop r))) _ _
      (fun i => y (.inl i)) (fun i hi => (hi (List.mem_finRange i)).elim)
    · intro k a b
      rw [← lin]; congr 1; funext j
      cases j <;> simp only [l,mix,drop,axpy] <;> split <;> grind
    · intro i
      by_cases h : i ∈ ban
      · have a : l (drop (unitVec i)) = axpy 1 y y := by
          have e (j : Pad) : drop (unitVec (F:=F) i) j = 0 := by
            simp only [drop,unitVec]; grind
          funext j; cases j <;> simp only [l,mix,e,axpy] <;> grind
        rw [a,lin]; grind
      · have a : drop (unitVec (F:=F) i) = unitVec i := by
          funext j; simp only [drop,unitVec]; grind
        rw [a]; exact miss i h
  rw [lin,zero] at he; grind

abbrev Stage (F : Type) := List Pad × Scales F

def pickMove (p : Public Data F) (g : Claim Data F) (ban : List Pad) (s : Stage F)
    (qs : List (Q F)) (q : Q F) :=
  (options p g s.2 ban s.1).find? fun a =>
    gap p s.2 s.1 qs q (column p a.2 a.1) != 0

-- Process the tail first. A missing pivot leaves the state unchanged.
-- The proof distinguishes a redundant row from a stalled construction.
def build (p : Public Data F) (g : Claim Data F) (v : Scales F) (ban : List Pad) :
    List (Q F) → Stage F
  | [] => ([],v)
  | q::qs =>
    let s := build p g v ban qs
    match pickMove p g ban s qs q with
    | none => s
    | some (i,w) => (i::s.1,splice p i w s.2)

def Room (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (qs : List (Q F)) (q : Q F) :=
  ∀ ban : List Pad, ban.length ≤ 1 → Bypass ban (q::qs) →
    let s := build p g v ban qs
    let f := gap p s.2 s.1 qs q
    (∃ z : Z F, Silent qs z ∧ dot z q.row ≠ 0) →
    (∃ j, coeffAt f j ≠ 0) →
    (∀ i, i ∉ ban → f (column p s.2 i) = 0) →
    ∃ i, i ∉ ban ∧ i ∉ s.1 ∧ Separates p g f i

def Enough (p : Public Data F) (g : Claim Data F) (v : Scales F) :
    List (Q F) → Prop
  | [] => True
  | q::qs => Room p g v qs q ∧ Enough p g v qs

def Built (p : Public Data F) (g : Claim Data F) (v : Scales F) (ban : List Pad)
    (qs : List (Q F)) :=
  let s := build p g v ban qs
  s.1.length ≤ qs.length ∧ (∀ i ∈ ban, i ∉ s.1) ∧
    key p g s.2 = key p g v ∧ Handles p s.2 s.1 qs

theorem construct (p : Public Data F) (g : Claim Data F) (v : Scales F) (ban : List Pad)
    (hb : ban.length ≤ 1) (qs : List (Q F)) (bp : Bypass ban qs) (ok : Enough p g v qs) :
    Built p g v ban qs := by
  induction qs with
  | nil => exact ⟨by simp [build],by simp [build],rfl,fun _ => ⟨fun _ => 0,fun _ _ => rfl,by simp⟩⟩
  | cons q qs ih =>
    rw [Enough] at ok
    specialize ih (by
      intro z; obtain ⟨y,e,a⟩ := bp z
      exact ⟨y,e,fun t ht => a t (by simp [ht])⟩) ok.2
    unfold Built at ih ⊢
    rw [build]
    generalize hs : build p g v ban qs = s at ih ⊢
    obtain ⟨is,u⟩ := s
    obtain ⟨len,avoid,keyEq,h⟩ := ih
    dsimp only at len avoid keyEq h ⊢
    let f := gap p u is qs q
    have lin : Lin f := gapLin _ _ _ _ _
    have eq : ∀ z, Silent qs z → f z = dot z q.row := gapSilent _ _ _ _ _
    cases hit : pickMove p g ban (is,u) qs q with
    | some a =>
      obtain ⟨i,w⟩ := a
      unfold pickMove at hit
      have m := List.mem_of_find?_eq_some hit
      have nz : f (column p w i) ≠ 0 := by simpa [f] using List.find?_some hit
      obtain ⟨hi,free,e⟩ := optionSafe p g u ban is i w m
      refine ⟨by simpa using len,?_,(keySpliceAt p g i w u e).trans keyEq,
        insertFresh p u w is qs q h i free nz⟩
      intro j hj
      exact fun m => (avoid j hj) ((List.mem_cons.mp m).resolve_left
        (by intro a; subst j; exact hi hj))
    | none =>
      refine ⟨by simp; omega,avoid,keyEq,?_⟩
      have absent (i w) (m : (i,w) ∈ options p g u ban is) : f (column p w i) = 0 := by
        unfold pickMove at hit
        simpa [f] using List.find?_eq_none.mp hit (i,w) m
      have miss (i) (hi : i ∉ ban) := absent i u (currentMem p g u ban is i hi)
      by_cases new : ∃ z : Z F, Silent qs z ∧ dot z q.row ≠ 0
      · have data (j) : coeffAt f j = 0 := by
          apply Classical.byContradiction; intro ne
          have room := ok.1 ban hb bp
          rw [hs] at room
          obtain ⟨i,hi,free,sep⟩ := room new ⟨j,ne⟩ miss
          obtain ⟨w,m,nz⟩ := activate p g u ban is f lin i hi free (miss i hi) sep
          exact nz (absent i w m)
        have zero := padGap p u ban qs q bp f lin eq data miss
        intro z
        obtain ⟨onIs,ans⟩ := corrected p u is qs h z
        refine ⟨_,onIs,?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with e | mem
        · subst t; have a := zero z; unfold f gap at a; grind
        · exact ans t mem
      intro z
      obtain ⟨r,hr,ans⟩ := h z
      refine ⟨r,hr,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e | mem
      · subst t
        let y := mix (setScales p u).mixer (fun _ => 0) r
        have hy (a) (ha : a ∈ qs) : dot y a.row = dot z a.row := ans a ha
        have quiet : Silent qs (axpy 1 y z) := by
          intro a ha; rw [dotAdd,hy a ha]; grind
        have zero : dot (axpy 1 y z) q.row = 0 :=
          Classical.byContradiction fun ne => new ⟨_,quiet,ne⟩
        rw [dotAdd] at zero
        change dot y q.row = _
        grind
      · exact ans t mem

#print axioms construct
end Layer.Direct.Witness
