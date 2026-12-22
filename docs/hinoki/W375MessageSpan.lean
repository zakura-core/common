/- After W375Columns. No placement or fold sequence prevents a
   nonzero-scale completion for the 256 final message rows alone. -/
import W375Columns
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1000000

-- Follow one nonzero coefficient through the low-bit folds.
omit [DecidableEq F] in
theorem path (d : Draws F) (n : Nat) (hn : n ≤ 8) :
    ∃ j < 2^n, ∃ c : F, c ≠ 0 ∧ ∀ (z : Z F) (i : Nat) (y : F),
      (∀ k < 2^n, dot z (input (i*2^n+k)) = if k = j then y else 0) →
        dot z (msg d n i) = c*y := by
  induction n with
  | zero =>
    refine ⟨0,by decide,1,by grind,?_⟩
    intro z i y h
    have e := h 0 (by decide)
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero,ite_true] at e
    change dot z (input i) = 1*y
    rw [e]; grind
  | succ n ih =>
    obtain ⟨j,hj,c,nz,hit⟩ := ih (by omega)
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
    rw [Nat.pow_succ]
    by_cases ex : x = 1
    · refine ⟨m+j,by unfold m; omega,c,nz,?_⟩
      intro z i y h
      have high := hit z (2*i+1) y (by
        intro k hk
        rw [hi,Nat.pow_succ,h _ (by unfold m; omega)]; simp)
      rw [splitRow,high,ex]; grind
    · refine ⟨j,by omega,(x+1)*c,by have := Field.inv_mul_cancel nz; grind,?_⟩
      intro z i y h
      have low := hit z (2*i) y (by
        intro k hk; rw [lo,Nat.pow_succ,h _ (by omega)])
      have high := hit z (2*i+1) 0 (by
        intro k hk
        rw [hi,Nat.pow_succ,h _ (by unfold m; omega),ite_eq_right (show m+k ≠ j by unfold m; omega)]; simp)
      rw [splitRow,low,high]; grind

def lanePad (j : Nat) (i : Pad) := decide (i.val%256 = j)
def laneScale (j : Nat) (i : Data) : F := if i.2.val = j then 1 else 0

omit [DecidableEq F] in
theorem laneInput (r : Raw) (u : Pads F) (j k : Nat) (hk : k < 256) (i : Block) :
    dot (columns r (lanePad j) (laneScale j) u) (input (i.val*256+k)) =
      if k = j then initial (visit (extendRaw r) (fun _ => 1)) j u i else 0 := by
  have eq : input (i.val*256+k) (F:=F) = [(loc i ⟨k,hk⟩,1)] := by
    unfold input
    congr 3 <;> apply Fin.ext <;> simp only <;> omega
  rw [eq]
  by_cases h : k = j
  · subst j
    have e : (⟨k%256,by omega⟩ : Lane) = ⟨k,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    simp only [dot,initial,e,ite_true,loc]
    split
    · have b : (i.val*256+k)%256 = k := by omega
      simp [columns,lanePad,b,mix] <;> grind
    · simp [columns,laneScale,mix,anchor,visit] <;> grind
  · simp only [dot,ite_eq_right h,loc]
    split
    · have b : (i.val*256+k)%256 = k := by omega
      simp [columns,lanePad,b,h] <;> grind
    · simp [columns,laneScale,h] <;> grind

theorem messageCompletion (p : Public Data F) (d : Draws F) (r : Raw)
    (e : Experiment F) (a : Accepted F) :
    ∃ w ∈ a.values, ∀ y : Block → F, ∃ u : Pads F, ∀ i : Block,
      noise (placed p r w).mixer u (msg d 8 i.val) = y i := by
  obtain ⟨j,hj,c,nz,hit⟩ := path d 8 (by decide)
  let rows := List.ofFn fun i : Block => (⟨msg d 8 i.val,0⟩ : Q F)
  have onto (y : Block → F) : ∃ u : Pads F, ∀ i : Block,
      dot (columns r (lanePad j) (laneScale j) u) (msg d 8 i.val) = y i := by
    have ok : Legal (visit (extendRaw r) (fun _ => (1:F))) := visitLegal _ _ (by intro; grind)
    obtain ⟨u,h⟩ := initialFull ok j (fun i => c⁻¹*y i)
    refine ⟨u,fun i => ?_⟩
    rw [hit _ i.val (c⁻¹*y i) (by
      intro k hk; rw [laneInput r u j k hk i,h])]
    exact offsetChoice _ _ nz
  have cover : CoversRows rows (answers r (lanePad j) (laneScale j (F:=F))) := by
    intro z
    obtain ⟨u,h⟩ := onto (fun i => dot z (msg d 8 i.val))
    refine ⟨u,fun q hq => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact h i
  obtain ⟨w,good,cov⟩ := restore p r _ _ rows (by rw [List.length_ofFn]; decide) e cover
  refine ⟨w,(a.support _).2 good,fun y => ?_⟩
  obtain ⟨u,h⟩ := onto y
  obtain ⟨t,ht⟩ := cov (columns r (lanePad j) (laneScale j) u)
  exact ⟨t,fun i => (ht _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans (h i)⟩

#print axioms messageCompletion
end Layer.RandomMixer
