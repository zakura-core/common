/- Transport a homogeneous claim through the concrete BEEP schedule.
   Check after W375Concrete. -/
import W375Concrete
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening Schedule
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 1200000

def Van (z : Z F) (m : Words F) (n : Nat) (w : Vec F) := dot z (gather m w n) = 0

omit [IsCharP F 2] in
theorem gatherSucc (z : Z F) (m : Words F) (n : Nat) (w : Vec F) :
    dot z (gather m w (n+1)) = dot z (gather m w n) + w n * dot z (m n) := by
  simp only [gather,List.range_succ,List.flatMap_append,List.flatMap_singleton,appendDot,scaleDot]

omit [IsCharP F 2] in
theorem blend (z : Z F) (m : Words F) (n : Nat) (u v : Vec F) (c : F) :
    dot z (gather m (fun i => c*u i+v i) n) =
      c*dot z (gather m u n) + dot z (gather m v n) := by
  induction n with
  | zero => simp [gather,dot] <;> grind
  | succ n ih => rw [gatherSucc,ih,gatherSucc z m n u,gatherSucc z m n v]; grind

omit [IsCharP F 2] in
theorem combineVan {z : Z F} {m : Words F} {n : Nat} {u v : Vec F} (c : F)
    (a : Van z m n u) (b : Van z m n v) : Van z m n (fun i => c*u i+v i) := by
  unfold Van at *
  rw [blend,a,b]; grind

omit [IsCharP F 2] in
theorem sumVan {A : Type} {z : Z F} {m : Words F} {n : Nat} (l : List A)
    (c : A → F) (v : A → Vec F) (h : ∀ a ∈ l, Van z m n (v a)) :
    Van z m n (fun i => W375Projection.sum (fun a => c a * v a i) l) := by
  induction l with
  | nil =>
    simp only [W375Projection.sum,Van]
    induction n with
    | zero => rfl
    | succ n ih => rw [gatherSucc,ih (fun _ hx => by cases hx)]; grind
  | cons a l ih =>
    exact combineVan (c a) (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

def foldedVec (w : Vec F) (x : F) : Vec F := fun i => w (2*i) + x*(w (2*i)+w (2*i+1))
def evalVec (w : Nat → Line F) (x : F) : Vec F := fun i => (w i).eval x

omit [IsCharP F 2] in
theorem pairRows (z : Z F) (m : Words F) (w : Nat → Line F) (n : Nat) (x t : F) :
    let ps := (cellsAt m w n).map (atPoint x)
    dot z (rows before ps) = dot z (gather m (evalVec w x) (2*n)) ∧
    dot z (rows (folded t) ps) =
      dot z (gather (foldWords m t) (foldedVec (evalVec w x) t) n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    simp only [rows,cellsAt] at a b ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,List.flatMap_append,
      List.flatMap_singleton,appendDot,a,b,Nat.mul_succ]
    rw [gatherSucc z m (2*n+1),gatherSucc z m (2*n),gatherSucc z (foldWords m t)]
    simp only [atPoint,before,folded,appendDot,scaleDot,evalVec,foldWords,foldedVec]
    grind

omit [IsCharP F 2] in
theorem foldVan (z : Z F) (m : Words F) (w : Vec F) (n : Nat) (x : F)
    (h : ∀ j : Fin 2, Van z (lane m 2 j.val) n w) : Van z (foldWords m x) n w := by
  have e : dot z (gather (foldWords m x) w n) =
      (1+x)*dot z (gather (lane m 2 0) w n) + x*dot z (gather (lane m 2 1) w n) := by
    clear h
    induction n with
    | zero => simp [gather,dot] <;> grind
    | succ n ih =>
      simp only [gatherSucc,ih,foldWords,lane,Nat.add_zero,appendDot,scaleDot]
      grind
  have a := h 0
  have b := h 1
  unfold Van at *
  simp only [Fin.val_zero,Fin.val_one] at a b; rw [e,a,b]; grind

omit [IsCharP F 2] in
theorem msgNext (d : Draws F) (i : Fin 8) :
    msg d (i.val+1) = foldWords (msg d i.val) (d.fold i) := by
  have hi : i.val < (folds d).length := by rw [folds,List.length_ofFn]; exact i.isLt
  rw [msg,msg,List.take_add_one,List.getElem?_eq_getElem hi,Option.toList_some,List.foldl_append,List.foldl_cons,List.foldl_nil]
  simp only [folds,List.getElem_ofFn]

omit [IsCharP F 2] in
theorem laneVan {z : Z F} {m : Words F} {n : Nat} {w : Vec F} {k : Nat} (x : F)
    (h : ∀ j < 2*k, Van z (lane m (2*k) j) n w) :
    ∀ j < k, Van z (lane (foldWords m x) k j) n w := by
  intro j hj
  have eq : lane (foldWords m x) k j =
      foldWords (fun i => m (2*k*(i/2)+2*j+i%2)) x := by
    funext i
    simp only [lane,foldWords]
    rw [show 2*k*((2*i+1)/2)+2*j+(2*i+1)%2 = 2*(k*i+j)+1 by
          rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]; grind,
        show 2*k*(2*i/2)+2*j+2*i%2 = 2*(k*i+j) by
          rw [show 2*i/2=i by omega,show 2*i%2=0 by omega]; grind]
  rw [eq]
  apply foldVan
  intro b
  have e : lane (fun i => m (2*k*(i/2)+2*j+i%2)) 2 b.val =
      lane m (2*k) (2*j+b.val) := by
    funext i
    simp only [lane,show ∀ i, (2*i+b.val)/2=i by intro; omega,
      show ∀ i, (2*i+b.val)%2=b.val by intro; omega,Nat.add_assoc]
  rw [e]; exact h _ (by omega)

omit [IsCharP F 2] in
theorem switchVan (z : Z F) (d : Draws F) (w : Vec F)
    (h : ∀ j < 16, Van z (lane input 16 j) 4096 w) : Van z (msg d 4) 4096 w := by
  have h₁ := laneVan (k:=8) (d.fold 0) h
  have h₂ := laneVan (k:=4) (d.fold 1) h₁
  have h₃ := laneVan (k:=2) (d.fold 2) h₂
  have h₄ := laneVan (k:=1) (d.fold 3) h₃ 0 (by decide)
  have one (m : Words F) : lane m 1 0 = m := by funext i; simp [lane]
  rw [one] at h₄
  have e (n : Nat) (hn : n < 8) :
      msg d (n+1) = foldWords (msg d n) (d.fold ⟨n,hn⟩) := msgNext d ⟨n,hn⟩
  rw [e 3 (by decide),e 2 (by decide),e 1 (by decide),e 0 (by decide)]
  exact h₄

-- A difference of transcripts has zero pins, DEEP pairs, first leaves
-- and switch evaluations. These are precisely the contributions to batches.
structure ZeroBatches (z : Z F) (bits : Nat → F) (d : Draws F) : Prop where
  pins : ∀ i, Van z input 65536 (interleaved bits 16 (d.pins i))
  pairs : ∀ r < 8, ∀ j < (if r < 4 then 6 else 5), ∀ k : Fin 2,
    Van z (lane (msg d r) 2 k.val) (half r) (deep bits r (sample d r j))
  switchPins : ∀ i, Van z (msg d 4) 4096 (novel bits (d.switch i) 12)
  leaves : ∀ i, ∀ j < 16, Van z (lane input 16 j) 4096 (novel bits (bits (d.first i).val) 12)

omit [IsCharP F 2] in
theorem extraVan {z : Z F} {bits : Nat → F} {d : Draws F} (h : ZeroBatches z bits d) :
    Van z (msg d 4) 4096 (switchExtra bits d) := by
  have a := sumVan (List.finRange 2) (fun j => d.switchBatch ⟨j.val+1,by omega⟩)
    (fun j => novel bits (d.switch j) 12) (fun j _ => h.switchPins j)
  have b := sumVan (List.finRange 31) (fun j => d.switchBatch ⟨j.val+3,by omega⟩)
    (fun j => novel bits (bits (d.first j).val) 12) (fun j _ => switchVan z d _ (h.leaves j))
  have c := combineVan 1 a b
  simp only [Semiring.one_mul] at c
  exact c

def running (bits : Nat → F) (d : Draws F) (v : Vec F) (x : F) (r : Nat) :=
  evalVec (weights bits d v r) x

omit [IsCharP F 2] in
theorem nextWeight (bits : Nat → F) (d : Draws F) (v : Vec F) (x : F) (r : Fin 8) :
    let a := fun i => factor d r.val 0 *
      foldedVec (running bits d v x r.val) (d.fold r) i + dots bits d r.val i
    running bits d v x (r.val+1) =
      if r.val = 3 then fun i => d.switchBatch 0*a i + switchExtra bits d i else a := by
  funext i
  simp only [running,evalVec,weights,Nat.mod_eq_of_lt r.isLt,Fin.eta,foldedVec]
  split
  · have e := updateEval (weights bits d v r.val (2*i)) (weights bits d v r.val (2*i+1))
      (d.fold r) (factor d r.val 0) (dots bits d r.val i) x
    simp only [Line.eval] at *
    grind
  · exact updateEval _ _ _ _ _ _

omit [IsCharP F 2] in
theorem carryVan {z : Z F} {bits : Nat → F} {d : Draws F} (h : ZeroBatches z bits d)
    (v : Vec F) (x : F) (r : Fin 8)
    (old : Van z (msg d (r.val+1)) (half r.val)
      (foldedVec (running bits d v x r.val) (d.fold r))) :
    Van z (msg d (r.val+1)) (half r.val) (running bits d v x (r.val+1)) := by
  have b : Van z (msg d (r.val+1)) (half r.val) (dots bits d r.val) := by
    rw [msgNext]
    exact sumVan (List.range (if r.val < 4 then 6 else 5)) (fun j => factor d r.val (j+1))
      (fun j => deep bits r.val (sample d r.val j))
      (fun j hj => foldVan _ _ _ _ _ (h.pairs r.val r.isLt j (List.mem_range.mp hj)))
  have a := combineVan (factor d r.val 0) old b
  rw [nextWeight]
  split
  next e =>
    have extra : Van z (msg d (r.val+1)) (half r.val) (switchExtra bits d) := by
      rw [e]; exact extraVan h
    exact combineVan _ a extra
  next => exact a

end Layer.Concrete
