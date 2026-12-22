/- Concrete wide BEEP field rows, after W375Schedule (Lean 4.36).
   A field point and bit representation determine the normalized novel
   basis. No evaluation rows or sumcheck coefficients are caller inputs.
   Keep target weight and target value separate. Work on differences of
   payloads with the same target, so all correction offsets are zero. -/
import W375Schedule
namespace Layer.Concrete
open Lean.Grind Joint Coverage Opening Schedule
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 1000000

abbrev Vec (F : Type) := Nat → F
abbrev Words (F : Type) := Nat → R F

def subspace (norms : List F) (z : F) := norms.foldl (fun v c => v*(v+c)) z

def norms (bits : Nat → F) : Nat → List F
| 0 => []
| n+1 => let ns := norms bits n; ns ++ [subspace ns (bits (2^n))]

def novel (bits : Nat → F) (z : F) : Nat → Vec F
| 0 => fun _ => 1
| n+1 => fun i =>
  let ns := norms bits n
  let a := novel bits z n i
  if i.testBit n then a * (subspace ns z * (subspace ns (bits (2^n)))⁻¹) else a

def interleaved (bits : Nat → F) (lanes : Nat) (z : F) : Vec F :=
  fun i => novel bits (z^lanes) 12 (i/lanes) * z^(i%lanes)

-- Fold pairs at low bits first. Index order within a block is unchanged.
def input : Words F := fun j =>
  [(loc ⟨j/256%256,by omega⟩ ⟨j%256,by omega⟩,1)]

def foldWords (m : Words F) (x : F) : Words F := fun i =>
  mulRow x (m (2*i+1) ++ m (2*i)) ++ m (2*i)

def gather (m : Words F) (w : Vec F) (n : Nat) : R F :=
  (List.range n).flatMap fun i => mulRow (w i) (m i)

def lane (m : Words F) (stride j : Nat) : Words F := fun i => m (stride*i+j)

def half (r : Nat) := 2^(15-r)

-- Only the first fold uses the interleaved evaluation. Each subsequent
-- DEEP point opens both halves in the ordinary novel basis.
def deep (bits : Nat → F) (r : Nat) (z : F) :=
  if r = 0 then interleaved bits 8 z else novel bits z (15-r)

def leaf (bits : Nat → F) (m : Words F) (log pos j : Nat) :=
  gather (lane m 16 j) (novel bits (bits pos) log) (2^log)

structure Draws (F : Type) where
  pins : Fin 2 → F
  fold : Fin 8 → F
  samples₁ : Fin 4 → Fin 6 → F
  samples₂ : Fin 4 → Fin 5 → F
  switch : Fin 2 → F
  first : Fin 31 → Fin 524288
  last : Fin 27 → Fin 65536
  firstSorted : ∀ i j, i < j → first i < first j
  lastSorted : ∀ i j, i < j → last i < last j
  pinBatch : Fin 2 → F
  batch₁ : Fin 4 → Fin 7 → F
  batch₂ : Fin 4 → Fin 6 → F
  switchBatch : Fin 34 → F

def folds (d : Draws F) := List.ofFn d.fold
def msg (d : Draws F) (r : Nat) : Words F := ((folds d).take r).foldl foldWords input

def sample (d : Draws F) (r j : Nat) : F :=
  if h : r < 4 then d.samples₁ ⟨r,h⟩ ⟨j%6,by omega⟩
  else d.samples₂ ⟨(r-4)%4,by omega⟩ ⟨j%5,by omega⟩

def factor (d : Draws F) (r j : Nat) : F :=
  if h : r < 4 then d.batch₁ ⟨r,h⟩ ⟨j%7,by omega⟩
  else d.batch₂ ⟨(r-4)%4,by omega⟩ ⟨j%6,by omega⟩

open W375Projection in
def omitLane [DecidableEq F] (d : Draws F) :=
  (eqWeights ((folds d).drop 4)).findIdx (· != 0)

def sent [DecidableEq F] (d : Draws F) (i : Fin 15) :=
  if i.val < omitLane d then i.val else i.val+1

def dots (bits : Nat → F) (d : Draws F) (r : Nat) (i : Nat) :=
  W375Projection.sum (fun j => factor d r (j+1) *
    deep bits r (sample d r j) i) (List.range (if r < 4 then 6 else 5))

def switchExtra (bits : Nat → F) (d : Draws F) (i : Nat) :=
  W375Projection.sum (fun j : Fin 2 => d.switchBatch ⟨j.val+1,by omega⟩ *
    novel bits (d.switch j) 12 i) (List.finRange 2) +
  W375Projection.sum (fun j : Fin 31 => d.switchBatch ⟨j.val+3,by omega⟩ *
    novel bits (bits (d.first j).val) 12 i) (List.finRange 31)

-- Initial target multiplier is the line parameter. The switch batch
-- follows the fourth DEEP batch. Its query weights use the folded leaves.
def weights (bits : Nat → F) (d : Draws F) (target : Vec F) : Nat → Nat → Line F
| 0 => fun i => ⟨W375Projection.sum (fun j => d.pinBatch j *
    interleaved bits 16 (d.pins j) i) (List.finRange 2),target i⟩
| r+1 => fun i =>
  let w := weights bits d target r
  let a := update (w (2*i)) (w (2*i+1)) (d.fold ⟨r%8,by omega⟩) (factor d r 0) (dots bits d r i)
  if r = 3 then ⟨d.switchBatch 0*a.base + switchExtra bits d i,d.switchBatch 0*a.slope⟩ else a

def cellsAt (m : Words F) (w : Nat → Line F) (n : Nat) :=
  (List.range n).map fun i => Cell.mk (m (2*i)) (m (2*i+1)) (w (2*i)) (w (2*i+1))

def deepRow (bits : Nat → F) (d : Draws F) (r j : Nat) : R F :=
  gather (lane (msg d r) 2 (j%2)) (deep bits r (sample d r (j/2))) (half r)

def wide [DecidableEq F] (bits : Nat → F) (d : Draws F) (target : Vec F) : Wide F where
  pins i := ⟨gather input (interleaved bits 16 (d.pins i)) 65536,0⟩
  deep₁ i j := ⟨deepRow bits d i.val j.val,0⟩
  switchPins i := ⟨gather (msg d 4) (novel bits (d.switch i) 12) 4096,0⟩
  first i j := ⟨leaf bits input 12 (d.first i).val j.val,0⟩
  deep₂ i j := ⟨deepRow bits d (i.val+4) j.val,0⟩
  message i := ⟨msg d 8 i.val,0⟩
  last i j := ⟨leaf bits (msg d 4) 8 (d.last i).val (sent d j),0⟩
  cells i := cellsAt (msg d i.val) (weights bits d target i.val) (half i.val)
  offsets _ _ _ := 0
