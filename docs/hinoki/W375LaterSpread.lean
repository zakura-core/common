/- Balance the number of possible support lists against biased shuffle hits. -/
import W375LaterSpace
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 6200
attribute [local irreducible] dataSlots wide fixed masks

private theorem band (m bound rate width repetitions : Nat) {n : Nat} (hi : m ≤ bound)
    (per : 2^rate * bound^width ≤ 1680^width)
    (length : width * repetitions = n)
    (pay : 2304 + 4*(1267-m) ≤ rate*repetitions) :
    2^(2304+4*(1267-m)) * m^n ≤ 1680^n := by
  have b := Nat.pow_le_pow_left per repetitions
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,length] at b
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) pay)
    (Nat.pow_le_pow_left hi _)) b

-- Smaller column sets have a lower chance of receiving each address.
def supportCut (m : Nat) := if m ≤ 1001 then 4800 else 6000

private theorem rates (m : Nat) (cap : m ≤ 1252) :
    2^(2304+4*(1267-m)) * m^(supportCut m) ≤ 1680^(supportCut m) := by
  unfold supportCut
  split
  · rename_i lo
    by_cases h0 : m ≤ 500
    · exact band m 500 8 5 960 h0 (by decide) rfl (by omega)
    by_cases h1 : m ≤ 700
    · exact band m 700 6 5 960 h1 (by decide) rfl (by omega)
    by_cases h2 : m ≤ 850
    · exact band m 850 24 25 192 h2 (by decide) rfl (by omega)
    by_cases h3 : m ≤ 900
    · exact band m 900 5 6 800 h3 (by decide) rfl (by omega)
    by_cases h4 : m ≤ 950
    · exact band m 950 4 5 960 h4 (by decide) rfl (by omega)
    by_cases h5 : m ≤ 980
    · exact band m 980 3 4 1200 h5 (by decide) rfl (by omega)
    exact band m 1001 29 40 120 lo (by decide) rfl (by omega)
  · rename_i hi
    by_cases d : m ≤ 1100
    · exact band m 1100 3 5 1200 d (by decide) rfl (by omega)
    by_cases a' : m ≤ 1150
    · exact band m 1150 1 2 3000 a' (by decide) rfl (by omega)
    by_cases e : m ≤ 1200
    · exact band m 1200 12 25 240 e (by decide) rfl (by omega)
    by_cases b' : m ≤ 1225
    · exact band m 1225 9 20 300 b' (by decide) rfl (by omega)
    exact band m 1252 21 50 120 cap (by decide) rfl (by omega)

private theorem payTraces (m t x y : Nat) (cap : m ≤ 1252)
    (size : 15^(supportCut m)*t ≤ 16^(1267-m)*16^(supportCut m))
    (hit : 1792^(supportCut m)*x ≤ t*(m^(supportCut m)*y)) :
    2^2304*x ≤ y := by
  have h := rates m cap
  rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^4 = 16 by rfl] at h
  generalize (supportCut m) = n at *
  generalize (2304:Nat) = k at *
  have b : 2^k * (15^n * (1792^n * x)) ≤
      16^n * 1680^n * y := by
    calc
      _ ≤ 2^k * (15^n * (t*(m^n*y))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hit)
      _ = (15^n*t) * (2^k * m^n * y) := by ac_rfl
      _ ≤ (16^(1267-m)*16^n) * (2^k * m^n * y) := Nat.mul_le_mul_right _ size
      _ = 16^n * (2^k * 16^(1267-m) * m^n) * y := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) (by decide : 0 < (26880:Nat)))
  rw [← Nat.mul_assoc (15^n),← Nat.mul_pow,← Nat.mul_pow,
      Nat.mul_left_comm] at b
  exact b


def crowdedMask (bits : Nat → F) (e : Experiment F) (d : Draws F)
    (bs : List Pad) (r : Raw) :=
  let fs := candidates (directions e.field bits d) bs r
  ¬capacity bs.length fs.length ∧ (supportCut bs.length) ≤ (activeData (shortened bits d r bs)).length

theorem crowdedMaskCost (bits : Nat → F) (d : Draws F) (s : Sampling F)
    (e : Experiment F) (bs : List Pad) (mb : bs ∈ masks) :
    2^2304 * count s.raw (crowdedMask bits e d bs) ≤ s.raw.length := by
  classical
  let qs := fixed (wide bits d (fun _ => 0))
  let ts := traces dataSlots qs (1267-bs.length) (supportCut bs.length)
  have cap := (maskSpec bs mb).2.2
  have len : qs.length = 1249 := (sizes _ 0).1
  let event := fun (js : List Data) (r : Raw) => Ordered js ∧ js.length = (supportCut bs.length) ∧ lands bs js r
  have b := unionScaled ts s.raw event (1792^(supportCut bs.length)) (bs.length^(supportCut bs.length)*s.raw.length) (by
    intro js _
    by_cases ok : Ordered js ∧ js.length = (supportCut bs.length)
    · have a := maskLands s bs (by omega) js ok.1
      rw [ok.2] at a
      exact Nat.le_trans (Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ h => h.2.2))) a
    · unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro r _; simp only [decide_eq_true_eq]; exact fun h => ok ⟨h.1,h.2.1⟩)]
      simp)
  apply payTraces bs.length ts.length _ _ cap (traceCount _ _ _ _)
  apply Nat.le_trans _ b
  apply Nat.mul_le_mul_left
  apply monotoneCount
  intro r hr
  let fs := allDirections bits d r bs e.field
  have nd : fs.Nodup := uniqueNodup _
  have rows (f) (hf : f ∈ fs) : InRows qs f := (familyRows _ _ _ _ _ _ hf).1
  have large : ¬capacity bs.length fs.length := by
    intro h
    apply hr.1
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (familySize bits d r bs e.field))) h
  have le : (supportCut bs.length) ≤ (familyLive fs dataSlots).length := by
    unfold fs; rw [allLive]; exact hr.2
  refine ⟨_,traceFamily dataSlots qs fs nd e bs.length cap large rows
    (1267-bs.length) (supportCut bs.length) (by omega) le,
    List.Pairwise.take (List.Pairwise.filter _ orderedData),?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left le]
  · intro j hj
    obtain ⟨f,hf,nz⟩ := List.any_eq_true.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2
    exact (familyRows _ _ _ _ _ _ hf).2 j (List.mem_filter.mpr ⟨dataMem _,nz⟩)

theorem crowdedMasks (bits : Nat → F) (d : Draws F) (s : Sampling F) (e : Experiment F) :
    2^256 * count s.raw (fun r => ∃ bs ∈ masks, crowdedMask bits e d bs r) ≤ s.raw.length := by
  have b := unionScaled masks s.raw (crowdedMask bits e d) (2^2304) s.raw.length
    (crowdedMaskCost bits d s e)
  have cap : masks.length ≤ 2^2048 := by
    unfold masks
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [subsetCount,List.length_finRange]; omega)
  have c := Nat.le_trans b (Nat.mul_le_mul_right _ cap)
  rw [show (2:Nat)^2304 = 2^2048 * 2^256 by decide,Nat.mul_assoc] at c
  exact Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos _)

#print axioms crowdedMasks

end Layer.Direct.Witness
