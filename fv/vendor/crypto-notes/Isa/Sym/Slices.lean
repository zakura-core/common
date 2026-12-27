import Isa.IR
import Isa.Sym.Trie
/-!
# Operations on concatenations of slices

Constant shifts, masks, byte shuffles and bitwise operations with constants are carried out on
lists of slices.  Recursive functions are written with recursors for the kernel, and again by pattern
matching (names ending in `C`) for the compiler.  The proofs are in `SlicesSound.lean`.
-/
namespace Isa.Sym

def zeros (n : Nat) : Slice := ⟨.c 0, 0, n⟩
def ones (n : Nat) : Slice := ⟨.c (-1), 0, n⟩
def whole (a : Atom) : List Slice := [⟨a, 0, 64⟩]

/-- Exactly the first `n` bits (padded with zeros). -/
noncomputable def fit (l : List Slice) : Nat → List Slice :=
  List.rec (fun n => [zeros n])
    (fun s _ ih n => kif Nat.ble n s.len then [⟨s.src, s.lo, n⟩] else s :: ih (Nat.sub n s.len)) l

def fitC : List Slice → Nat → List Slice
  | [], n => [zeros n]
  | s :: r, n => bif Nat.ble n s.len then [⟨s.src, s.lo, n⟩] else s :: fitC r (n - s.len)

theorem fit_nil (n : Nat) : fit [] n = [zeros n] := rfl
theorem fit_cons (s : Slice) (r : List Slice) (n : Nat) :
    fit (s :: r) n = bif Nat.ble n s.len then [⟨s.src, s.lo, n⟩] else s :: fit r (n - s.len) := kif_eq ..

@[csimp] theorem fit_eq : @fit = @fitC := by
  funext l; induction l with
  | nil => rfl
  | cons s r ih => funext n; rw [fit_cons, fitC, ih]

/-- Without the first `n` bits. -/
noncomputable def skip (l : List Slice) : Nat → List Slice :=
  List.rec (fun _ => [])
    (fun s r ih n => kif Nat.ble s.len n then ih (Nat.sub n s.len) else ⟨s.src, Nat.add s.lo n, Nat.sub s.len n⟩ :: r) l

def skipC : List Slice → Nat → List Slice
  | [], _ => []
  | s :: r, n => bif Nat.ble s.len n then skipC r (n - s.len) else ⟨s.src, s.lo + n, s.len - n⟩ :: r

theorem skip_nil (n : Nat) : skip [] n = [] := rfl
theorem skip_cons (s : Slice) (r : List Slice) (n : Nat) :
    skip (s :: r) n = bif Nat.ble s.len n then skip r (n - s.len) else ⟨s.src, s.lo + n, s.len - n⟩ :: r := kif_eq ..

@[csimp] theorem skip_eq : @skip = @skipC := by
  funext l; induction l with
  | nil => rfl
  | cons s r ih => funext n; rw [skip_cons, skipC, ih]

/-- The bits of `l`, then zeros up to place `n`, then `t`; `none` if `l` is longer than `n`. -/
noncomputable def below (t l : List Slice) : Nat → Option (List Slice) :=
  List.rec (fun n => some (zeros n :: t))
    (fun s _ ih n => kif Nat.ble s.len n then (ih (Nat.sub n s.len)).map (s :: ·) else none) l

def belowC (t : List Slice) : List Slice → Nat → Option (List Slice)
  | [], n => some (zeros n :: t)
  | s :: r, n => bif Nat.ble s.len n then (belowC t r (n - s.len)).map (s :: ·) else none

theorem below_nil (t : List Slice) (n : Nat) : below t [] n = some (zeros n :: t) := rfl
theorem below_cons (t : List Slice) (s : Slice) (r : List Slice) (n : Nat) :
    below t (s :: r) n = bif Nat.ble s.len n then (below t r (n - s.len)).map (s :: ·) else none := kif_eq ..

@[csimp] theorem below_eq : @below = @belowC := by
  funext t l; induction l with
  | nil => rfl
  | cons s r ih => funext n; rw [below_cons, belowC, ih]

/-- The union of `x` and `y`, where `y` begins with zeros over the length of `x`. -/
def above (x y : List Slice) : Option (List Slice) :=
  match y with
  | [] => none
  | s :: t =>
    match s.src with
    | .c v => kif Nat.beq v.toNat 0 then below t x s.len else none
    | .n _ => none

def _root_.Isa.Slice.nat (v : W) (s : Slice) : Nat := Nat.mod (Nat.shiftRight v.toNat s.lo) (Nat.pow 2 s.len)

theorem nat_eq (s : Slice) (v : W) : s.nat v = (v.toNat >>> s.lo) % 2 ^ s.len := rfl

def consC (s : Slice) (v : W) : List Slice → List Slice
  | [] => kif Nat.beq (s.nat v) 0 then [] else [⟨.c (BitVec.ofNat 64 (s.nat v)), 0, s.len⟩]
  | t :: r =>
    match t.src with
    | .c u =>
        kif Nat.ble (Nat.add s.len t.len) 64 then
          ⟨.c (BitVec.ofNat 64 (Nat.add (s.nat v) (Nat.mul (Nat.pow 2 s.len) (t.nat u)))), 0, Nat.add s.len t.len⟩ :: r
        else s :: t :: r
    | .n _ => ⟨.c (BitVec.ofNat 64 (s.nat v)), 0, s.len⟩ :: t :: r

def consN (s : Slice) (i : Nat) : List Slice → List Slice
  | [] => [s]
  | t :: r =>
    match t.src with
    | .c _ => s :: t :: r
    | .n j =>
        kif Nat.beq i j then
          kif Nat.beq (Nat.add s.lo s.len) t.lo then ⟨.n i, s.lo, Nat.add s.len t.len⟩ :: r else s :: t :: r
        else s :: t :: r

/-- Put a slice in front of a normalised list: drop it if empty, join it with its neighbour, drop final zeros. -/
def consNorm (s : Slice) (r : List Slice) : List Slice :=
  kif Nat.beq s.len 0 then r else
  match s.src with
  | .c v => consC s v r
  | .n i => consN s i r

noncomputable def norm (l : List Slice) : List Slice := List.rec [] (fun s _ ih => consNorm s ih) l

def normC : List Slice → List Slice
  | [] => []
  | s :: r => consNorm s (normC r)

theorem norm_cons (s : Slice) (r : List Slice) : norm (s :: r) = consNorm s (norm r) := rfl

@[csimp] theorem norm_eq : @norm = @normC := by
  funext l; induction l with
  | nil => rfl
  | cons s r ih => rw [norm_cons, normC, ih]

/-- Length of the run of equal bits at the start of a constant slice (only a choice of where to cut). -/
def _root_.Isa.Slice.run (s : Slice) : Nat :=
  match s.src with
  | .n _ => s.len
  | .c v =>
      let x := s.nat v
      let y := bif Nat.beq (x % 2) 0 then x + 2 ^ s.len else x + 1
      min s.len (Nat.log2 (y ^^^ (y - 1)))

/-- A slice of `m` bits is all zeros, all ones, or bits of a node. -/
inductive Kind where
  | k (b : Bool)
  | v (id lo : Nat)

def _root_.Isa.Slice.kind (s : Slice) (m : Nat) : Option Kind :=
  match s.src with
  | .n i => some (.v i s.lo)
  | .c v =>
      let x := (v.toNat >>> s.lo) % 2 ^ m
      bif Nat.beq x 0 then some (.k false) else bif Nat.beq (x + 1) (2 ^ m) then some (.k true) else none

def Kind.at (x : Bool) : Kind → Bool
  | .k b => b
  | .v _ _ => x

/-- The one variable among kinds, if they don't name two. -/
def Kind.join : Option (Nat × Nat) → Kind → Option (Option (Nat × Nat))
  | o, .k _ => some o
  | none, .v i l => some (some (i, l))
  | some (j, m), .v i l => bif Nat.beq i j && Nat.beq l m then some (some (j, m)) else none

def ternAt (imm : Nat) (a b c : Bool) : Bool := imm.testBit (4 * a.toNat + 2 * b.toNat + c.toNat)

def ternKinds (imm m : Nat) (ka kb kc : Kind) : Option Slice :=
  match ((Kind.join none ka).bind (Kind.join · kb)).bind (Kind.join · kc) with
  | none => none
  | some o =>
    match ternAt imm (ka.at false) (kb.at false) (kc.at false), ternAt imm (ka.at true) (kb.at true) (kc.at true), o with
    | false, false, _ => some (zeros m)
    | true, true, _ => some (ones m)
    | false, true, some (i, l) => some ⟨.n i, l, m⟩
    | _, _, _ => none

/-- The constant `false` in place of a first argument on which `f` doesn't depend. -/
def dropArg (f : Bool → Bool → Bool → Bool) (ka kb kc : Kind) : Kind :=
  let same := fun y z => f false (kb.at y) (kc.at z) == f true (kb.at y) (kc.at z)
  bif same false false && same false true && same true false && same true true then .k false else ka

/-- With `full`, arguments that don't matter are left out first. -/
def ternChunk (full : Bool) (imm m : Nat) (a b c : Slice) : Option Slice :=
  match a.kind m, b.kind m, c.kind m with
  | some ka, some kb, some kc =>
    bif full then
      let ka := dropArg (ternAt imm) ka kb kc
      let kb := dropArg (fun y x z => ternAt imm x y z) kb ka kc
      let kc := dropArg (fun z x y => ternAt imm x y z) kc ka kb
      ternKinds imm m ka kb kc
    else ternKinds imm m ka kb kc
  | _, _, _ => none

/-- Bitwise function of three lists on their first `n` bits, where every piece of the result is a
constant or a piece of an argument. -/
def ternZip (full : Bool) (imm : Nat) : Nat → Nat → List Slice → List Slice → List Slice → Option (List Slice)
  | 0, _, _, _, _ => none
  | f + 1, n, a :: ra, b :: rb, c :: rc =>
      let m := min n (min a.run (min b.run c.run))
      bif Nat.beq m 0 || Nat.blt 64 m then none else
      match ternChunk full imm m a b c with
      | none => none
      | some s =>
        bif Nat.beq m n then some [s] else
        (ternZip full imm f (n - m) (skip (a :: ra) m) (skip (b :: rb) m) (skip (c :: rc) m)).map (s :: ·)
  | _, _, _, _, _ => none

def ternSlices (full : Bool) (imm : Nat) (a b c : List Slice) : Option (List Slice) :=
  ternZip full imm 40 64 (fit a 64) (fit b 64) (fit c 64)

end Isa.Sym
