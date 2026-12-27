import Isa.Contract
import Isa.Sym.Value
/-!
# Symbolic memory

Memory is kept as cells of eight bytes, named by a base and an index.  Loads and stores of other
sizes or offsets are put together from pieces of cells; a cell may be known in part.  The proofs are in `MemSound.lean`.
-/
namespace Isa.Sym
open Core X86

/-- A value and the numbers of the bytes of the cell that it does not describe. -/
abbrev Cell := SV × List Nat

structure SMem where
  cells : Trie (Trie (Cell × Bool))    -- base, then index; the flag says that the cell is in `written`
  written : List (Nat × Nat)         -- the cells that were stored to
  deriving Inhabited

def _root_.Isa.Region.covers (r : Region) (b o size : Nat) : Bool :=
  Nat.beq r.base b && Nat.ble r.lo o && Nat.ble (o + size) r.hi

/-- One region covers the access, a writable one if it stores. -/
def accOk (rs : List Region) (b o size : Nat) (st : Bool) : Bool :=
  rs.any fun r => r.covers b o size && (!st || r.w)

def allBytes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

def within (r n j : Nat) : Bool := Nat.ble r j && Nat.blt j (r + n)

/-- The value of a cell, if it describes the bytes `r .. r+n-1`. -/
def Cell.view (c : Cell) (r n : Nat) : SV := bif c.2.any (within r n) then .poison else c.1

def SV.isData : SV → Bool
  | .c _ | .n _ | .cat _ | .lazy .. => true
  | _ => false

/-- The bytes of cell `k` other than `r .. r+n-1` lie in no region. -/
def restOut (rs : List Region) (b k r n : Nat) : Bool :=
  [0, 1, 2, 3, 4, 5, 6, 7].all fun j => (Nat.ble r j && Nat.blt j (r + n)) || !accOk rs b (8 * k + j) 1 false

namespace SMem

def raw (m : SMem) (b k : Nat) : Option (Cell × Bool) :=
  match m.cells.get b with
  | none => none
  | some t => t.get k

def getPart (m : SMem) (b k r n : Nat) : Option SV := (m.raw b k).map (·.1.view r n)

def getCell (m : SMem) (b k : Nat) : Option SV := m.getPart b k 0 8

def put (m : SMem) (b k : Nat) (x : Cell × Bool) : Trie (Trie (Cell × Bool)) :=
  m.cells.set b (((m.cells.get b).getD .nil).set k x)

/-- Declare what a cell holds. -/
def setCell (m : SMem) (b k : Nat) (v : SV) : SMem := ⟨m.put b k ((v, []), false), m.written⟩

def storeCell (m : SMem) (b k : Nat) (v : Cell) : SMem :=
  match m.raw b k with
  | some (_, true) => ⟨m.put b k (v, true), m.written⟩
  | _ => ⟨m.put b k (v, true), (b, k) :: m.written⟩

/-- The cells of the data blocks. -/
def init (data : List Data) : SMem :=
  ⟨Trie.ofList (data.map fun d => Trie.ofList (d.words.map fun w => ((SV.c w, []), false))), []⟩

def vExt (v : SV) (lo len : Nat) (B : Bld) : SV × Bld := mkOp [] (.ext lo len) v (.c 0) (.c 0) B
def vShl (v : SV) (k : Nat) (B : Bld) : SV × Bld := mkOp [] .shl v (.c (BitVec.ofNat 64 k)) (.c 0) B
def vOr (v w : SV) (B : Bld) : SV × Bld := mkOp [] .or v w (.c 0) B

/-- `len ≤ 8` bytes from offset `o`, zero extended. -/
def loadWord (m : SMem) (b o len : Nat) (B : Bld) : Option (SV × Bld) :=
  let k := o / 8
  let r := o % 8
  match m.getPart b k r len with
  | none => none
  | some v =>
    bif Nat.ble (r + len) 8 then
      bif Nat.beq len 8 then some (v, B) else some (vExt v (8 * r) (8 * len) B)
    else
      match m.getPart b (k + 1) 0 (r + len - 8) with
      | none => none
      | some w =>
        let x := vExt v (8 * r) (64 - 8 * r) B
        let y := vExt w 0 (8 * (r + len - 8)) x.2
        let z := vShl y.1 (64 - 8 * r) y.2
        some (vOr x.1 z.1 z.2)

def loadN (m : SMem) (b : Nat) : Nat → Nat → Nat → Bld → Option (List SV × Bld)
  | 0, _, _, B => some ([], B)
  | n + 1, o, size, B =>
    match m.loadWord b o (min 8 size) B with
    | none => none
    | some (v, B) =>
      match loadN m b n (o + 8) (size - 8) B with
      | none => none
      | some (l, B) => some (v :: l, B)

/-- The words of `size` bytes from offset `o`. -/
def load (m : SMem) (b o size : Nat) (B : Bld) : Option (List SV × Bld) := m.loadN b ((size + 7) / 8) o size B

def patchS (old v : SV) (r n s : Nat) (B : Bld) : SV × Bld :=
  let a := vExt old 0 (8 * r) B
  let x := vExt v (8 * s) (8 * n) a.2
  let y := vShl x.1 (8 * r) x.2
  let z := vOr a.1 y.1 y.2
  let c := vExt old (8 * (r + n)) (64 - 8 * (r + n)) z.2
  let d := vShl c.1 (8 * (r + n)) c.2
  vOr z.1 d.1 d.2

/-- What is known of the bytes of a cell, as data. -/
def oldCell (m : SMem) (b k : Nat) : Cell :=
  match m.raw b k with
  | some (c, _) => bif c.1.isData then c else (.c 0, allBytes)
  | none => (.c 0, allBytes)

/-- Store the bytes `s .. s+n-1` of `v` at the bytes `r .. r+n-1` of cell `k`. -/
def storePiece (rs : List Region) (m : SMem) (b k r n s : Nat) (v : SV) (B : Bld) : Option (SMem × Bld) :=
  bif Nat.beq n 8 then some (m.storeCell b k (v, []), B) else
  bif restOut rs b k r n then
    let x := patchS (.c 0) v r n s B; some (m.storeCell b k (x.1, []), x.2)
  else
    let old := m.oldCell b k
    bif v.isData then
      let x := patchS old.1 v r n s B
      some (m.storeCell b k (x.1, old.2.filter fun j => !within r n j && accOk rs b (8 * k + j) 1 false), x.2)
    else some (m.storeCell b k (old.1, allBytes.filter fun j => within r n j || old.2.contains j), B)

/-- Store the first `len` bytes of `v`, `0 < len ≤ 8`, at offset `o`. -/
def storeWord (rs : List Region) (m : SMem) (b o len : Nat) (v : SV) (B : Bld) : Option (SMem × Bld) :=
  let k := o / 8
  let r := o % 8
  bif Nat.ble (r + len) 8 then storePiece rs m b k r len 0 v B else
  match storePiece rs m b k r (8 - r) 0 v B with
  | none => none
  | some (m, B) => storePiece rs m b (k + 1) 0 (r + len - 8) (8 - r) v B

/-- Store the first `size` bytes of the words at offset `o`. -/
def store (rs : List Region) (m : SMem) (b : Nat) : Nat → Nat → List SV → Bld → Option (SMem × Bld)
  | _, size, [], B => bif Nat.beq size 0 then some (m, B) else none
  | o, size, v :: l, B =>
    bif Nat.beq size 0 then some (m, B) else
    match storeWord rs m b o (min 8 size) v B with
    | none => none
    | some (m, B) => store rs m b (o + 8) (size - 8) l B

end SMem
end Isa.Sym
