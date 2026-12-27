import Isa.Sym.Mem
/-!
# Memory at the application of a contract

The bases of the callee are places in the regions of the caller.  The proofs are in `AppSound.lean`.
-/
namespace Isa.Sym
open Core X86

/-- Base of the callee, base of the caller, offset. -/
abbrev BaseMap := List (Nat × Nat × Nat)

def BaseMap.find : BaseMap → Nat → Option (Nat × Nat)
  | [], _ => none
  | e :: r, b => bif Nat.beq e.1 b then some e.2 else BaseMap.find r b

def BaseMap.get (nData : Nat) (μ : BaseMap) (b : Nat) : Option (Nat × Nat) :=
  bif Nat.blt b nData then some (b, 0) else μ.find b

/-- The addresses of the callee's bases. -/
def BaseMap.β (nData : Nat) (μ : BaseMap) (β : Nat → W) : Nat → W := fun b =>
  match μ.get nData b with
  | some (b', d) => addr β b' d
  | none => 0

/-- A region of the callee in the terms of the caller. -/
def BaseMap.region (nData : Nat) (μ : BaseMap) (r : Region) : Option Region :=
  match μ.get nData r.base with
  | some (b', d) => some ⟨b', d + r.lo, d + r.hi, r.w⟩
  | none => none

def _root_.Isa.Region.apart (r r' : Region) : Bool := !Nat.beq r.base r'.base || Nat.ble r.hi r'.lo || Nat.ble r'.hi r.lo

/-- The image of the region is not empty and lies in a region of the caller. -/
def regionIn (nData : Nat) (μ : BaseMap) (rs : List Region) (r : Region) : Bool :=
  match μ.region nData r with
  | some x => Nat.blt r.lo r.hi && Nat.ble nData r.base && (!r.w || Nat.ble nData x.base) &&
      accOk rs x.base x.lo (x.hi - x.lo) r.w
  | none => false

def regionsApart (nData : Nat) (μ : BaseMap) (r r' : Region) : Bool :=
  !(r.w || r'.w) || Nat.beq r.base r'.base ||
  match μ.region nData r, μ.region nData r' with
  | some x, some y => x.apart y
  | _, _ => false

def pairsAll {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (f a) && pairsAll f l

def dataAligns : Nat → List Data → List (Nat × Nat × Nat)
  | _, [] => []
  | j, d :: r => (j, d.align, 0) :: dataAligns (j + 1) r

def alignIn (nData : Nat) (μ : BaseMap) (al : List (Nat × Nat × Nat)) (a : Nat × Nat × Nat) : Bool :=
  match μ.get nData a.1 with
  | some (b', d) => Nat.beq (2 ^ 64 % a.2.1) 0 &&
      al.any fun x => Nat.beq x.1 b' && Nat.beq (x.2.1 % a.2.1) 0 && Nat.beq ((x.2.2 + d) % a.2.1) a.2.2
  | none => false

/-- The layout of the callee `c'` follows from that of the caller `c`. -/
def layoutOk (p : Program) (c c' : Contract) (μ : BaseMap) : Bool :=
  let n := p.data.length
  c'.regions.all (regionIn n μ (c.all p)) && pairsAll (regionsApart n μ) c'.regions &&
    c'.aligns.all (alignIn n μ (c.aligns ++ dataAligns 0 p.data))

/-- The number of bytes at the start of cell `k` beyond which it lies in no region. -/
def cellLen (rs : List Region) (b k : Nat) : Option Nat :=
  bif accOk rs b (8 * k) 8 false then some 8 else
  [1, 2, 3, 4, 5, 6, 7].find? fun n => accOk rs b (8 * k) n false && restOut rs b k 0 n

/-- What a cell of the callee holds. -/
def fetchCell (p : Program) (c' : Contract) (μ : BaseMap) (m : SMem) (b k : Nat) (B : Bld) : Option (SV × Bld) :=
  match μ.get p.data.length b, bif Nat.blt b p.data.length then none else cellLen c'.regions b k with
  | some (b', d), some n => m.loadWord b' (d + 8 * k) n B
  | _, _ => none

/-- Enter the cells that the callee has written; `rs` are the regions of the caller. -/
def putCells (p : Program) (rs : List Region) (c' : Contract) (μ : BaseMap) :
    SMem → List (Nat × Nat × SV) → Bld → Option (SMem × Bld)
  | m, [], B => some (m, B)
  | m, (b, k, v) :: l, B =>
    match μ.get p.data.length b, bif Nat.blt b p.data.length then none else cellLen c'.regions b k with
    | some (b', d), some n =>
      bif accOk rs b' (d + 8 * k) n true then
        match SMem.storeWord rs m b' (d + 8 * k) n v B with
        | none => none
        | some (m, B) => putCells p rs c' μ m l B
      else none
    | _, _ => none

end Isa.Sym
