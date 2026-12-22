/- Non-Boolean folds retain every lane of each final message block. -/
import W375FixedBudget
import W375MessageSpan
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Interior (d : Draws F) := ∀ i, d.fold i ≠ 0 ∧ d.fold i ≠ 1

omit [DecidableEq F] in
theorem everyPath (d : Draws F) (good : Interior d) (n : Nat) (hn : n ≤ 8) (j : Nat) (hj : j < 2^n) :
    ∃ c : F, c ≠ 0 ∧ ∀ (z : Z F) (i : Nat) (y : F),
      (∀ k < 2^n, dot z (input (i*2^n+k)) = if k = j then y else 0) →
        dot z (msg d n i) = c*y := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    subst j
    refine ⟨1,by grind,?_⟩
    intro z i y h
    have e := h 0 (by decide)
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero,ite_true] at e
    change dot z (input i) = 1*y
    rw [e]; grind
  | succ n ih =>
    let x := d.fold ⟨n,by omega⟩
    let m := 2^n
    have splitRow (z : Z F) (i : Nat) : dot z (msg d (n+1) i) =
        x*(dot z (msg d n (2*i+1)) + dot z (msg d n (2*i))) + dot z (msg d n (2*i)) := by
      rw [msgNext d ⟨n,by omega⟩]
      simp only [foldWords,scaleDot,appendDot,x]
    have lo (i k : Nat) : 2*i*2^n+k = i*2^(n+1)+k := by
      rw [Nat.pow_succ,Nat.mul_comm 2 i,Nat.mul_assoc,Nat.mul_comm 2 (2^n)]
    have hi (i k : Nat) : (2*i+1)*2^n+k = i*2^(n+1)+(m+k) := by
      rw [Nat.succ_mul,Nat.add_assoc,lo]
    rw [Nat.pow_succ] at hj ⊢
    have ex : x ≠ 1 := (good _).2
    have nx : x ≠ 0 := (good _).1
    by_cases lt : j < 2^n
    · obtain ⟨c,nz,hit⟩ := ih (by omega) j lt
      refine ⟨(x+1)*c,by have := Field.inv_mul_cancel nz; grind,?_⟩
      intro z i y h
      have low := hit z (2*i) y (by
        intro k hk; rw [lo,Nat.pow_succ,h _ (by omega)])
      have high := hit z (2*i+1) 0 (by
        intro k hk
        rw [hi,Nat.pow_succ,h _ (by unfold m; omega),ite_eq_right (show m+k ≠ j by unfold m; omega)]; simp)
      rw [splitRow,low,high]; grind

    · obtain ⟨c,nz,hit⟩ := ih (by omega) (j-m) (by unfold m; omega)
      refine ⟨x*c,by have := Field.inv_mul_cancel nz; grind,?_⟩
      intro z i y h
      have low := hit z (2*i) 0 (by
        intro k hk
        rw [lo,Nat.pow_succ,h _ (by omega),ite_eq_right (show k ≠ j by omega)]; simp)
      have high := hit z (2*i+1) y (by
        intro k hk
        rw [hi,Nat.pow_succ,h _ (by unfold m; omega)]
        unfold m; split <;> split <;> first | rfl | omega)
      rw [splitRow,low,high]; grind


omit [DecidableEq F] in
theorem blockDelta (d : Draws F) (h : Interior d) (b : Fin 248) (l : Lane) :
    ∃ c : F, c ≠ 0 ∧ ∀ i : Block,
      dot (unitVec (.inr (b,l))) (msg d 8 i.val) = if i.val = b.val+8 then c else 0 := by
  obtain ⟨c,nz,hit⟩ := everyPath d h 8 (by decide) l.val l.isLt
  refine ⟨c,nz,?_⟩
  intro i
  rw [hit _ _ (if i.val = b.val+8 then 1 else 0)]
  · split <;> grind
  intro k hk
  change k < 256 at hk
  have eq : input (i.val*256+k) (F:=F) = [(loc i ⟨k,hk⟩,1)] := by
    unfold input
    congr 3 <;> apply Fin.ext <;> simp only <;> omega
  change dot _ (input (i.val*256+k)) = _
  rw [eq]
  simp only [dot,unitVec,loc]
  split <;> simp [Prod.ext_iff,Fin.ext_iff] <;> grind



def messages (d : Draws F) (i : Block) : Q F := ⟨msg d 8 i.val,0⟩

omit [DecidableEq F] in
theorem laneActive (d : Draws F) (h : Interior d) (f : Z F → F)
    (hf : InRows (List.ofFn (messages d)) f) (b : Fin 248) (l t : Lane)
    (nz : coeffAt f (b,l) ≠ 0) : coeffAt f (b,t) ≠ 0 := by
  obtain ⟨c,_,hc⟩ := blockDelta d h b l
  obtain ⟨a,na,ha⟩ := blockDelta d h b t
  let x : Z F := unitVec (.inr (b,t))
  let y : Z F := unitVec (.inr (b,l))
  have zero := hf.2 (axpy (c*a⁻¹) x y) (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    rw [dotAdd]
    change c*a⁻¹*dot (unitVec _) (msg d 8 i.val) + dot (unitVec _) (msg d 8 i.val) = 0
    rw [ha,hc]
    have := Field.inv_mul_cancel na
    split <;> grind)
  rw [hf.1] at zero
  change f y ≠ 0 at nz
  change f x ≠ 0
  grind

def activeBlocks (f : Z F → F) :=
  (List.finRange 248).filter fun b => coeffAt f (b,0) != 0

theorem liveBlocks (d : Draws F) (h : Interior d) (f : Z F → F)
    (hf : InRows (List.ofFn (messages d)) f) :
    (live f dataSlots).length = 256 * (activeBlocks f).length := by
  unfold live dataSlots activeBlocks
  generalize List.finRange 248 = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_cons]
    split
    next nz =>
      rw [List.filter_eq_self.mpr (by
        intro j hj
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hj
        exact bne_iff_ne.mpr (laneActive d h f hf b 0 l (bne_iff_ne.mp nz)))]
      rw [List.length_map,List.length_finRange,List.length_cons]; omega
    next zero =>
      rw [List.filter_eq_nil_iff.mpr (by
        intro j hj
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hj
        intro nz
        exact zero (bne_iff_ne.mpr (laneActive d h f hf b l 0 (bne_iff_ne.mp nz))))]
      simp

#print axioms liveBlocks

end Layer.Direct.Witness
