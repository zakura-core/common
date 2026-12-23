/- After W375LocalSpan and W375DirectSampling. Before any scale has
   changed, the first failed column test yields a functional of the
   original rows. This avoids conditioning the sampler on greedy choices. -/
import W375LocalSpan
import W375DirectSampling
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def InRows (qs : List (Q F)) (f : Z F → F) := Lin f ∧ ∀ z, Silent qs z → f z = 0

def Vanishes (p : Public Data F) (v : Scales F) (f : Z F → F) (i : Pad) :=
  ∀ j, j ≠ i → f (column p v j) = 0

def Residual (p : Public Data F) (v : Scales F) (qs : List (Q F)) :=
  ∃ f, InRows qs f ∧ (∃ j, coeffAt f j ≠ 0) ∧ ∃ i, Vanishes p v f i

omit [IsCharP F 2] [DecidableEq F] in
theorem restrictRows (p : Public Data F) (v : Scales F) (qs ts : List (Q F))
    (sub : ∀ q ∈ qs, q ∈ ts) (h : Residual p v qs) : Residual p v ts := by
  obtain ⟨f,⟨lin,zero⟩,data,miss⟩ := h
  exact ⟨f,⟨lin,fun z hz => zero z (fun q hq => hz q (sub q hq))⟩,data,miss⟩

omit [IsCharP F 2] [DecidableEq F] in
theorem oneBan (p : Public Data F) (v : Scales F) (f : Z F → F)
    (ban : List Pad) (hb : ban.length ≤ 1) (miss : ∀ i, i ∉ ban → f (column p v i) = 0) :
    ∃ i, Vanishes p v f i := by
  match ban with
  | [] => exact ⟨0,fun i _ => miss i (by simp)⟩
  | [j] => exact ⟨j,fun i h => miss i (by simp [h])⟩
  | _::_::_ => simp at hb

-- A first hit in the appended list implies every current column missed.
omit [IsCharP F 2] in
theorem firstChoice (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (ban is : List Pad) (f : Z F → F) (i : Pad) (w : Scales F)
    (hit : (options p g v ban is).find? (fun a => f (column p a.2 a.1) != 0) = some (i,w))
    (ne : w ≠ v) : ∀ j, j ∉ ban → f (column p v j) = 0 := by
  unfold options at hit
  rw [List.find?_append] at hit
  cases h : List.find? (fun a : Pad × Scales F => f (column p a.2 a.1) != 0)
      (((List.finRange 2048).filter fun k => decide (k ∉ ban)).map fun k => (k,v)) with
  | some a =>
    rw [h] at hit
    have e : a = (i,w) := Option.some.inj hit
    have mem := List.mem_of_find?_eq_some h
    rw [e] at mem
    obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
    exact (ne (congrArg Prod.snd eq).symm).elim
  | none =>
    intro j hj
    simpa using List.find?_eq_none.mp h (j,v)
      (List.mem_map.mpr ⟨j,by simp [List.mem_finRange,hj],rfl⟩)

theorem originalScales (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (ban : List Pad) (hb : ban.length ≤ 1) (qs : List (Q F)) (clean : ¬Residual p v qs) :
    (build p g v ban qs).2 = v := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    specialize ih (fun h => clean (restrictRows p v qs _ (fun t ht => by simp [ht]) h))
    rw [build]
    generalize hs : build p g v ban qs = s at ih ⊢
    obtain ⟨is,u⟩ := s
    change u = v at ih; subst u
    split
    · rfl
    next i w hit =>
      by_cases same : w = v
      · change splice p i w v = v; funext j; simp [splice,same]
      let f := gap p v is qs q
      unfold pickMove at hit
      have miss := firstChoice p g v ban is f i w hit same
      have lin : Lin f := gapLin _ _ _ _ _
      have mem := List.mem_of_find?_eq_some hit
      have hi := (optionSafe p g v ban is i w mem).1
      have nz : f (column p w i) ≠ 0 := by simpa [f] using List.find?_some hit
      have data : ∃ j, coeffAt f j ≠ 0 := by
        apply Classical.byContradiction; intro no
        exact nz ((onlyPads f lin (fun j => Classical.byContradiction fun ne => no ⟨j,ne⟩)
          (column p w i) (column p v i) (fun _ => rfl)).trans (miss i hi))
      apply False.elim; apply clean
      refine ⟨f,⟨lin,?_⟩,data,oneBan p v f ban hb miss⟩
      intro z hz
      exact (gapSilent p v is qs q z (fun t ht => hz t (by simp [ht]))).trans (hz q (by simp))

theorem enoughOriginal (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (qs : List (Q F)) (clean : ¬Residual p v qs) : Enough p g v qs := by
  induction qs with
  | nil => exact True.intro
  | cons q qs ih =>
    have prev : ¬Residual p v qs :=
      fun h => clean (restrictRows p v qs _ (fun t ht => by simp [ht]) h)
    rw [Enough]
    refine ⟨?_,ih prev⟩
    intro ban hb _ s f _ data miss
    exfalso; apply clean
    have e : s.2 = v := originalScales p g v ban hb qs prev
    rw [e] at miss
    refine ⟨f,⟨gapLin _ _ _ _ _,?_⟩,data,oneBan p v f ban hb miss⟩
    intro z hz
    exact (gapSilent p s.2 s.1 qs q z (fun t ht => hz t (by simp [ht]))).trans (hz q (by simp))

theorem fixedOriginal (p : Public Data F) (g : Claim Data F) (v : Scales F)
    (bits : Nat → F) (d : Draws F)
    (clean : ¬Residual p v (fixed (wide bits d (fun _ => 0)))) :
    FixedReady p g v bits d := by
  let b := key p g v
  have a : Enough p g v (part bits d b false ++ part bits d b true) := by
    apply enoughOriginal
    exact fun h => clean (restrictRows p v _ (fixed (wide bits d b))
      (fun q hq => (layoutMem bits d b q).mpr hq) h)
  unfold FixedReady
  suffices h : ∀ hi, Enough p g v (hi ++ part bits d b true) →
      Ready p g v (part bits d b true) hi from h _ a
  intro hi
  induction hi with
  | nil => exact fun _ => True.intro
  | cons q qs ih =>
    rw [List.cons_append,Enough,Ready]
    exact fun h => ⟨h.1,ih h.2⟩

#print axioms fixedOriginal

end Layer.Direct.Witness
