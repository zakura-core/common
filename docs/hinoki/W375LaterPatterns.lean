/- Count the union of the supports of a whole family, paying only for pivots it can lose. -/
import W375LaterRank
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] dataSlots wide fixed masks

def familyLive (fs : List (Z F → F)) (js : List Data) :=
  js.filter fun j => fs.any fun f => coeffAt f j != 0

-- When every candidate vanishes at a pivot, that generator can be
-- removed for the entire family. A large family limits such removals.
noncomputable def traces : List Data → List (Q F) → Nat → Nat → List (List Data)
  | [], _, _, n => if n = 0 then [[]] else []
  | j::js, qs, k, n =>
    match n with
    | 0 => [[]]
    | a+1 =>
      match qs.find? (fun q => probe j q != 0) with
      | none => traces js qs k (a+1)
      | some q => (traces js qs k a).map (j :: ·) ++
          if k = 0 then [] else traces js (removeAt qs j q) (k-1) (a+1)

omit [IsCharP F 2] in
theorem traceCount (js : List Data) (qs : List (Q F)) (k n : Nat) :
    15^n * (traces js qs k n).length ≤ 16^k * 16^n := by
  induction js generalizing qs k n with
  | nil =>
    cases n <;> simp [traces]
    exact Nat.one_le_pow _ _ (by decide)
  | cons j js ih =>
    cases n with
    | zero => simp [traces]; exact Nat.one_le_pow _ _ (by decide)
    | succ n =>
      rw [traces]
      cases e : qs.find? (fun q => probe j q != 0) with
      | none => exact ih _ _ _
      | some q =>
        have a := Nat.mul_le_mul_left 15 (ih qs k n)
        have b : 15^(n+1) * (if k = 0 then [] else traces js (removeAt qs j q) (k-1) (n+1)).length
            ≤ 16^k * 16^n := by
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
            apply Nat.le_trans (ih _ _ _)
            rw [Nat.pow_succ,Nat.pow_succ]; exact Nat.le_of_eq (by ac_rfl)
        simp only [List.length_append,List.length_map,Nat.mul_add]
        rw [show (15:Nat)^(n+1) = 15*15^n from Nat.pow_succ',Nat.mul_assoc]
        rw [Nat.pow_succ'] at b
        rw [show (16:Nat)^(n+1) = 16^n * 16 by rw [Nat.pow_succ],← Nat.mul_assoc (16^k) (16^n) 16]
        omega

theorem traceFamily (js : List Data) (qs : List (Q F)) (fs : List (Z F → F))
    (nd : fs.Nodup) (e : Experiment F) (m : Nat) (cap : m ≤ 1252)
    (large : ¬capacity m fs.length) (h : ∀ f ∈ fs, InRows qs f)
    (k n : Nat) (room : qs.length + 18 ≤ k + m)
    (le : n ≤ (familyLive fs js).length) :
    (familyLive fs js).take n ∈ traces js qs k n := by
  classical
  induction js generalizing qs k n with
  | nil => simp [familyLive] at le; simp [traces,le]
  | cons j js ih =>
    cases n with
    | zero => simp [traces]
    | succ n =>
      rw [traces]
      simp only [familyLive,List.filter_cons] at le ⊢
      cases eq : qs.find? (fun q => probe j q != 0) with
      | none =>
        have no : ¬(fs.any fun f => coeffAt f j != 0) = true := by
          intro hit
          obtain ⟨f,hf,nz⟩ := List.any_eq_true.mp hit
          apply bne_iff_ne.mp nz
          apply (h f hf).2
          intro t ht; change probe j t = 0
          simpa using List.find?_eq_none.mp eq t ht
        rw [ite_eq_right no] at le ⊢
        exact ih qs h _ _ room le
      | some q =>
        split at le
        next yes =>
          rw [ite_eq_left yes,List.take_succ_cons]
          exact List.mem_append_left _ (List.mem_map.mpr
            ⟨_,ih qs h k n room (by simpa [familyLive] using le),rfl⟩)
        next no =>
          rw [ite_eq_right no]
          have nz : probe j q ≠ 0 := by simpa using List.find?_some eq
          have sub (f) (hf : f ∈ fs) : InRows (removeAt qs j q) f :=
            reduceForm qs j q nz f (h f hf) (Classical.byContradiction fun ne =>
              no (List.any_eq_true.mpr ⟨f,hf,bne_iff_ne.mpr ne⟩))
          have len : qs.length = (removeAt qs j q).length+1 := by
            have mem := List.mem_of_find?_eq_some eq
            rw [removeAt,List.length_map,List.length_erase_of_mem mem]
            have := List.length_pos_of_mem mem; omega
          have pos : k ≠ 0 := by
            intro z
            apply large
            apply capacityFromLength m (removeAt qs j q).length _ cap _ (by omega)
            rw [← e.size,← formCount]
            exact nd.length_le_of_subset (fun f hf => represented _ _ _ (sub f hf))
          apply List.mem_append_right
          rw [ite_eq_right pos]
          exact ih _ sub _ _ (by omega) le

#print axioms traceFamily

end Layer.Direct.Witness
