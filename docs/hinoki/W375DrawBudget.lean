/- After W375Obstruction. Count exceptional field values by resampling.
   Each excluded value can depend on all the other draws, including
   the sorted query positions. -/
import W375Obstruction
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

-- The query positions are not field draws. In particular this type
-- cannot be used to charge a query coincidence as a field equality.
inductive Coordinate where
  | pin (i : Fin 2)
  | fold (i : Fin 8)
  | sampleFirst (i : Fin 4) (j : Fin 6)
  | sampleLast (i : Fin 4) (j : Fin 5)
  | switch (i : Fin 2)
  | pinBatch (i : Fin 2)
  | batchFirst (i : Fin 4) (j : Fin 7)
  | batchLast (i : Fin 4) (j : Fin 6)
  | switchBatch (i : Fin 34)

def read (d : Draws F) : Coordinate → F
  | .pin i => d.pins i
  | .fold i => d.fold i
  | .sampleFirst i j => d.samples₁ i j
  | .sampleLast i j => d.samples₂ i j
  | .switch i => d.switch i
  | .pinBatch i => d.pinBatch i
  | .batchFirst i j => d.batch₁ i j
  | .batchLast i j => d.batch₂ i j
  | .switchBatch i => d.switchBatch i

def write (d : Draws F) (x : F) : Coordinate → Draws F
  | .pin i => {d with pins := fun k => if k=i then x else d.pins k}
  | .fold i => {d with fold := fun k => if k=i then x else d.fold k}
  | .sampleFirst i j => {d with samples₁ := fun k l => if k=i ∧ l=j then x else d.samples₁ k l}
  | .sampleLast i j => {d with samples₂ := fun k l => if k=i ∧ l=j then x else d.samples₂ k l}
  | .switch i => {d with switch := fun k => if k=i then x else d.switch k}
  | .pinBatch i => {d with pinBatch := fun k => if k=i then x else d.pinBatch k}
  | .batchFirst i j => {d with batch₁ := fun k l => if k=i ∧ l=j then x else d.batch₁ k l}
  | .batchLast i j => {d with batch₂ := fun k l => if k=i ∧ l=j then x else d.batch₂ k l}
  | .switchBatch i => {d with switchBatch := fun k => if k=i then x else d.switchBatch k}

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem readWrite (d : Draws F) (x : F) (i : Coordinate) : read (write d x i) i = x := by
  cases i <;> simp [read,write]

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem overwrite (d : Draws F) (x y : F) (i : Coordinate) :
    write (write d x i) y i = write d y i := by
  cases i <;> simp [write] <;> funext k <;>
    first | (split <;> grind) | (funext l; split <;> grind)

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem reset (d : Draws F) (i : Coordinate) : write d (read d i) i = d := by
  cases i <;> simp only [write,read] <;> congr 1 <;> funext k <;>
    first | (split <;> grind) | (funext l; split <;> grind)

structure Guess (F : Type) where
  coord : Coordinate
  predict : Draws F → F

def matchesGuess (g : Guess F) (d : Draws F) :=
  read d g.coord = g.predict (write d 0 g.coord)

omit [IsCharP F 2] [DecidableEq F] in
theorem guessCost (g : Guess F) (e : Experiment F) :
    count e.draws (matchesGuess g) ≤ e.draws.length / 2^128 := by
  classical
  let ds := e.draws.filter fun d => decide (matchesGuess g d)
  let src := Salted.pairs ds (fun _ => e.field.elems)
  let send := fun t : Draws F × F => write t.1 t.2 g.coord
  have inv (d : Draws F) (x : F) (h : (d,x) ∈ src) :
      write (send (d,x)) (g.predict (write (send (d,x)) 0 g.coord)) g.coord = d := by
    have m : matchesGuess g d := of_decide_eq_true
      (List.mem_filter.mp (Salted.memPairs.mp h).1).2
    unfold matchesGuess at m
    simp only [send,overwrite,← m,reset]
  have inj : (src.map send).Nodup := by
    apply List.pairwise_map.mpr
    have n := Salted.distinctPairs ds e.field.elems
      (List.Nodup.sublist List.filter_sublist e.distinct) e.field.nd
    apply List.Pairwise.imp_of_mem _ n
    rintro ⟨d,x⟩ ⟨t,y⟩ hd ht ne eq
    have a := inv d x hd
    rw [eq,inv t y ht] at a
    have b := congrArg (fun v => read v g.coord) eq
    simp only [send,readWrite] at b
    exact ne (Prod.ext a.symm b)
  have h := inj.length_le_of_subset (l₂ := e.draws) (fun _ _ => e.exhaustive _)
  rw [List.length_map,Salted.countPairs,e.size] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^128)).2 h
-- A family can repeat guesses to use fewer than 63 exclusions.
theorem fromSelection (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (g : Fin 63 → Guess F)
    (select : ∀ d, (∀ j, ¬matchesGuess (g j) d) → Selection (wide bits d (fun _ => 0))) :
    2^122 * impossible p bits s e ≤ samples s e := by
  let except := fun d => ∃ j, matchesGuess (g j) d
  apply obstructionTarget p bits s e except
  · exact fun d h => select d (fun j m => h ⟨j,m⟩)
  have h := Coverage.union e.draws except
    (fun n d => matchesGuess (g ⟨n%63,by omega⟩) d) 63 (e.draws.length / 2^128)
    (by
      rintro d _ ⟨j,hj⟩
      exact ⟨j.val,j.isLt,by simpa only [Nat.mod_eq_of_lt j.isLt,Fin.eta] using hj⟩)
    (fun _ _ => guessCost _ e)
  apply Nat.le_trans (Nat.mul_le_mul_left (2^128) h)
  rw [Nat.mul_left_comm,Nat.mul_comm (2^128)]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

#print axioms fromSelection
end Layer.RandomMixer
