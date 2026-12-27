import Hinoki.Product
import Spec.Dot

/-! Arithmetic of the two optimized ProductSum implementations.
Each lane holds three unreduced products. The loop XORs these component
by component and reduces only once, after merging the lanes. -/
namespace Hinoki.DotProduct
open Spec.F128

abbrev Pair := Limb × Limb

structure Parts where
  lo : Pair
  mid : Pair
  hi : Pair

def zero : Parts := ⟨(0,0), (0,0), (0,0)⟩

def combine (x y : Parts) : Parts :=
  let plus := fun (a b : Pair) => (a.1 ^^^ b.1, a.2 ^^^ b.2)
  ⟨plus x.lo y.lo, plus x.mid y.mid, plus x.hi y.hi⟩

def parts (x y : Element) : Parts :=
  let a := x.extractLsb' 0 64
  let b := x.extractLsb' 64 64
  let c := y.extractLsb' 0 64
  let d := y.extractLsb' 64 64
  ⟨times a c, times (b ^^^ a) (d ^^^ c), times b d⟩

def finish (p : Parts) : Element :=
  let r := times p.hi.2 0x87
  let m0 := p.mid.1 ^^^ p.lo.1 ^^^ p.hi.1 ^^^ r.1
  let m1 := p.mid.2 ^^^ p.lo.2 ^^^ p.hi.2 ^^^ r.2
  let z := times (p.hi.1 ^^^ m1) 0x87
  (z.2 ^^^ (m0 ^^^ p.lo.2)) ++ (z.1 ^^^ p.lo.1)

theorem finish_zero : finish zero = 0 := by decide +kernel

theorem finish_parts (x y : Element) : finish (parts x y) = mul x y := by
  have split (v : Element) : v.extractLsb' 64 64 ++ v.extractLsb' 0 64 = v :=
    BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)
  exact (Product.formula (x.extractLsb' 0 64) (x.extractLsb' 64 64)
    (y.extractLsb' 0 64) (y.extractLsb' 64 64)).trans (by rw [split, split])

theorem finish_combine (x y : Parts) :
    finish (combine x y) = finish x ^^^ finish y := by
  simp only [finish, combine, times_xor]
  rw [BitVec.xor_append]
  congr 1 <;> ac_rfl

variable (a b : Nat → Element)

def term (i : Nat) := parts (a i) (b i)

/-- One register per part for each of two independent streams. -/
structure Lanes where
  first : Parts
  second : Parts

def Lanes.clear : Lanes := ⟨zero, zero⟩
def Lanes.fold (x : Lanes) := combine x.first x.second
def Lanes.merge (x y : Lanes) : Lanes :=
  ⟨combine x.first y.first, combine x.second y.second⟩

def pairAt (i : Nat) : Lanes := ⟨term a b i, term a b (i+1)⟩

private theorem fold_merge (x y : Lanes) :
    finish (x.merge y).fold = finish x.fold ^^^ finish y.fold := by
  simp only [Lanes.merge, Lanes.fold, finish_combine]
  ac_rfl

private theorem fold_clear : finish Lanes.clear.fold = 0 := by
  simp [Lanes.clear, Lanes.fold, finish_combine, finish_zero]

private theorem pair_step (i : Nat) :
    dot a b i ^^^ finish (pairAt a b i).fold = dot a b (i+2) := by
  simp only [pairAt, Lanes.fold, term, finish_combine, finish_parts, dot, BitVec.xor_assoc]

/-- The PCLMUL loop updates two XMM streams per iteration. -/
def pairs : Nat → Lanes
  | 0 => .clear
  | k+1 => (pairs k).merge (pairAt a b (2*k))

theorem pairs_correct (k : Nat) : finish (pairs a b k).fold = dot a b (2*k) := by
  induction k with
  | zero => exact fold_clear
  | succ k ih => rw [pairs, fold_merge, ih, pair_step, Nat.mul_succ]

/-- The wide loop updates two YMM streams, then XORs the two registers
before folding the lower and upper halves of the resulting register. -/
def quads : Nat → Lanes × Lanes
  | 0 => (.clear, .clear)
  | k+1 =>
    let p := quads k
    (p.1.merge (pairAt a b (4*k)), p.2.merge (pairAt a b (4*k+2)))

def joined (p : Lanes × Lanes) := (p.1.merge p.2).fold

theorem quads_correct (k : Nat) : finish (joined (quads a b k)) = dot a b (4*k) := by
  induction k with
  | zero => simp [quads, joined, fold_merge, fold_clear, dot]
  | succ k ih =>
    rw [quads, Nat.mul_succ]
    simp only [joined, fold_merge] at ih ⊢
    rw [show 4*k+4 = 4*k+2+2 by omega, ← pair_step, ← pair_step, ← ih]
    ac_rfl

def widePairs (n : Nat) :=
  let p := quads a b (n/4)
  let first := if 2 ≤ n%4 then p.1.merge (pairAt a b (4*(n/4))) else p.1
  joined (first, p.2)

theorem widePairs_correct (n : Nat) : finish (widePairs a b n) = dot a b (2*(n/2)) := by
  have h := quads_correct a b (n/4)
  unfold widePairs
  dsimp only
  split
  · rw [show 2*(n/2) = 4*(n/4)+2 by omega, ← pair_step, ← h]
    simp only [joined, fold_merge]
    ac_rfl
  · rw [show 2*(n/2) = 4*(n/4) by omega]
    exact h

/-- Both paths handle an odd last element. The narrow loop adds it to
the first stream before folding. The wide loop adds it after folding. -/
def narrow (n : Nat) :=
  let p := pairs a b (n/2)
  let first := if n%2 = 1 then combine p.first (term a b (n-1)) else p.first
  combine first p.second

def wide (n : Nat) :=
  let p := widePairs a b n
  if n%2 = 1 then combine p (term a b (n-1)) else p

theorem narrow_correct (n : Nat) : finish (narrow a b n) = dot a b n := by
  have h := pairs_correct a b (n/2)
  unfold narrow
  dsimp only
  split
  · rw [show 2*(n/2) = n-1 by omega] at h
    conv => rhs; rw [show n = (n-1)+1 by omega, dot]
    rw [← h]
    simp only [term, Lanes.fold, finish_combine, finish_parts]
    ac_rfl
  · rw [show 2*(n/2) = n by omega] at h
    exact h

theorem wide_correct (n : Nat) : finish (wide a b n) = dot a b n := by
  have h := widePairs_correct a b n
  unfold wide
  dsimp only
  split
  · rw [show 2*(n/2) = n-1 by omega] at h
    conv => rhs; rw [show n = (n-1)+1 by omega, dot]
    rw [finish_combine, h, term, finish_parts]
  · rw [show 2*(n/2) = n by omega] at h
    exact h

end Hinoki.DotProduct
