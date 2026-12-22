/- After the fourth fold, one complete residue lane determines the response. -/
import W375LaterSpace
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide fixed msg novel coords dataSlots

def beforeSwitch (s : Wide F) :=
  List.ofFn s.pins ++ block s.deep₁ ++ block s.first

def afterSwitch (s : Wide F) :=
  List.ofFn s.switchPins ++ block s.deep₂ ++ List.ofFn s.message ++ block s.last

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem earlyLength (s : Wide F) : (beforeSwitch s).length = 546 := by
  simp only [beforeSwitch,List.length_append,List.length_ofFn,blockSize]

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem switchOrder (s : Wide F) (q : Q F) :
    q ∈ fixed s ↔ q ∈ beforeSwitch s ++ afterSwitch s := by
  simp only [fixed,beforeSwitch,afterSwitch,List.mem_append]
  grind only

omit [DecidableEq F] in
theorem propagateFour (d : Draws F) (z : Z F)
    (silent : ∀ i < 4096, dot z (msg d 4 i) = 0)
    (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 8) (k : Nat) (hk : k < 2^(16-n)) :
    dot z (msg d n k) = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases eq : n+1 = 4
    · rw [eq] at hk ⊢; exact silent k hk
    have size : 2^(16-n) = 2^(16-(n+1))*2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [show msg d (n+1) = foldWords (msg d n) (d.fold ⟨n,by omega⟩) from
      msgNext d ⟨n,by omega⟩]
    simp only [foldWords,scaleDot,appendDot]
    rw [ih (by omega) (by omega) _ (by omega),ih (by omega) (by omega) _ (by omega)]
    grind

theorem switchSilent (bits : Nat → F) (d : Draws F) (z : Z F)
    (silent : ∀ i < 4096, dot z (msg d 4 i) = 0) :
    Silent (afterSwitch (wide bits d (fun _ => 0))) z := by
  intro q hq
  simp only [afterSwitch,List.mem_append,block,List.mem_flatMap,List.mem_ofFn] at hq
  rcases hq with ((⟨i,rfl⟩|⟨i,_,j,rfl⟩)|⟨i,rfl⟩)|⟨i,_,j,rfl⟩
  · simp only [wide]; exact vanishGather _ _ _ _ silent
  · simp only [wide,deepRow]
    apply vanishGather; intro k hk
    apply propagateFour d _ silent (i.val+4) (by omega) (by omega)
    unfold half at hk
    rw [show 16-(i.val+4) = 15-(i.val+4)+1 by omega,Nat.pow_succ]; omega
  · simp only [wide]; exact propagateFour d _ silent 8 (by decide) (by decide) i.val i.isLt
  · simp only [wide,leaf]
    apply vanishGather; intro k hk
    apply silent
    unfold sent; split <;> omega

omit [DecidableEq F] in
theorem laneDelta (d : Draws F) (good : Interior d) (l : Fin 16) :
    ∃ c : F, c ≠ 0 ∧ ∀ k < 4096, ∀ i < 4096,
      dot (unitVec (wordAt (16*k+l.val))) (msg d 4 i) = if i = k then c else 0 := by
  obtain ⟨c,nz,hit⟩ := everyPath d good 4 (by decide) l.val l.isLt
  refine ⟨c,nz,?_⟩
  intro k hk i hi
  rw [hit _ _ (if i = k then 1 else 0)]
  · split <;> grind
  intro j hj
  change dot _ [(wordAt (i*16+j),1)] = _
  simp only [dot,unitVec]
  by_cases eq : i*16+j = 16*k+l.val
  · rw [eq,ite_eq_left rfl,ite_eq_left (show j = l.val by omega),ite_eq_left (show i = k by omega)]
    grind
  · have ne : wordAt (i*16+j) ≠ wordAt (16*k+l.val) :=
      fun e => eq (wordEq _ _ (by omega) (by omega) e)
    rw [ite_eq_right (Ne.symm ne)]; grind

theorem laneDetect (bits : Nat → F) (d : Draws F) (good : Interior d)
    (l : Fin 16) (f : Z F → F) (hf : InRows (afterSwitch (wide bits d (fun _ => 0))) f)
    (zero : ∀ k < 4096, valueAt f l k = 0) : ∀ z, f z = 0 := by
  obtain ⟨c,nz,delta⟩ := laneDelta d good l
  intro z
  apply zeroOnBasis coords f hf.1 _ z (fun i hi => (hi (memCoords i)).elim)
  have word (n : Nat) (hn : n < 65536) : f (unitVec (wordAt n)) = 0 := by
    let m : Fin 16 := ⟨n%16,by omega⟩
    let k := n/16
    obtain ⟨b,_,v⟩ := laneDelta d good m
    have eq : 16*k+m.val = n := by simp only [k,m]; omega
    have a := hf.2 (axpy (b*c⁻¹) (unitVec (wordAt (16*k+l.val))) (unitVec (wordAt n)))
      (switchSilent bits d _ (by
        intro i hi
        have val := v k (by unfold k; omega) i hi
        rw [eq] at val
        rw [dotAdd,val,delta k (by unfold k; omega) i hi]
        have := Field.inv_mul_cancel nz
        split <;> grind))
    rw [hf.1,show f (unitVec (wordAt (16*k+l.val))) = 0 from zero k (by unfold k; omega)] at a
    grind
  intro i
  cases i with
  | inl i =>
    have w := word i.val (by omega)
    rw [wordPad _ i.isLt] at w; exact w
  | inr j =>
    obtain ⟨b,t⟩ := j
    rw [← wordData b t]; exact word _ (by omega)

#print axioms laneDetect

end Layer.Direct.Witness
