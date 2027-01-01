import Isa.Instr
/-!
# Meaning of the vector and mask instructions (trusted; tested against processors)

A vector register is eight 64-bit lanes.  An instruction is described element by element; `vec` applies
the write mask, packs the elements into lanes and clears the lanes above the destination's width.

Two simplifications make the model stricter than the processor: a masked memory operand is accessed
whole, and floating-point
instructions fault unless MXCSR is 0x1fbf (round to nearest, all exceptions masked, all flags set).
-/
namespace Isa.X86
open Core
namespace Vec

def zero : E := .c 0
def ones : E := .c (BitVec.allOnes 64)

/-- Lane `l` of a vector operand; a broadcast operand repeats an element of `bw` bits. -/
def lane (o : Operand) (bw l : Nat) : E :=
  match o with
  | .v n _ => .reg (Loc.v n l)
  | .mem m => if m.bcast then (if bw = 64 then .m 0 else .or (.m 0) (.shl (.m 0) 32)) else .m l
  | _ => zero

/-- Element `j` of `w` bits. -/
def el (o : Operand) (w j : Nat) : E :=
  if w = 64 then lane o 64 j else (lane o w (j * w / 64)).ext (j * w % 64) w

/-- The first `n` lanes as a table to select from. -/
def table (o : Operand) (n : Nat) : List Src :=
  (List.range n).map fun l => match o with
    | .v r _ => .loc (Loc.v r l)
    | .mem m => if m.bcast then .m 0 else .m l
    | _ => .c 0

/-- Element of `w` bits of a table of lanes; its number is bits `lo .. lo+len-1` of `x`. -/
def pick (t : List Src) (w : Nat) (x : E) (lo len : Nat) : E :=
  if w = 64 then .sel (x.ext lo len) t
  else
    let s := (64 / w).log2
    (E.op2 .shr (.sel (x.ext (lo + s) (len - s)) t) ((x.ext lo s).shl w.log2)).ext 0 w

def orAll : List E → E
  | [] => zero
  | [e] => e
  | e :: r => e.or (orAll r)

/-- Lane `l` of the vector whose `w`-bit elements are `f`. -/
def pack (w : Nat) (f : Nat → E) (l : Nat) : E :=
  if w = 64 then f l
  else orAll ((List.range (64 / w)).map fun t => ((f (l * (64 / w) + t)).ext 0 w).shl (t * w))

/-- The word whose bit `j < n` is bit 0 of `f j`. -/
def bits (n : Nat) (f : Nat → E) : E := orAll ((List.range n).map fun j => ((f j).ext 0 1).shl j)

def kbit (k j : Nat) : E := (E.reg (Loc.k k)).ext j 1

def memOf : List Operand → Option MemOp
  | [] => none
  | .mem m :: _ => some m
  | _ :: r => memOf r

/-- The load of the memory operand among `ops`, if there is one. -/
def load (ops : List Operand) (w size align : Nat) : Option Access :=
  (memOf ops).map fun m => { addr := m.addr, size := if m.bcast ∧ 32 ≤ w then w / 8 else size, align, load := true }

/-- All register operands have `n` bits. -/
def same (n : Nat) (ops : List Operand) : Bool :=
  (n == 128 || n == 256 || n == 512) && ops.all fun o => match o with
    | .v r b => b == n && r < 32
    | .mem _ | .imm _ => true
    | _ => false

def setLanes (d : Nat) (n : Nat) (f : Nat → E) : List (Loc × E) :=
  (List.range 8).map fun l => (Loc.v d l, if l < n then f l else zero)

/-- Writes the elements `f` of `w` bits to the first operand, a vector register, under the mask.
`size`: bytes of a memory source where that isn't the width of the destination. -/
def vec (i : Instr) (w : Nat) (f : Nat → E) (size : Option Nat := none) (aligned := false) : Option Micro :=
  match i.ops with
  | .v d n :: r =>
    let g := fun j => if i.mask = 0 then f j
      else .mux (kbit i.mask j) (f j) (if i.zero then zero else el (.v d n) w j)
    let sz := size.getD (n / 8)
    some { acc := load r w sz (if aligned then sz else 1), sets := setLanes d (n / 64) (pack w g) }
  | _ => none

/-- Stores `size` bytes, the elements `f`, to the first operand under the mask. -/
def store (i : Instr) (w size : Nat) (f : Nat → E) (aligned := false) : Option Micro :=
  match i.ops with
  | .mem m :: _ =>
    if m.bcast || i.zero then none else
    let g := fun j => if i.mask = 0 then f j else .mux (kbit i.mask j) (f j) (el (.mem m) w j)
    some { acc := some { addr := m.addr, size, align := if aligned then size else 1, load := i.mask ≠ 0,
                         store := (List.range ((size + 7) / 8)).map (pack w g) } }
  | _ => none

def width : Operand → Nat
  | .v _ n => n
  | _ => 0

def imm8 (v : W) : Nat := v.toNat % 256

/-! ### Shapes of operand lists -/

/-- d, a ↦ elements -/
def un (i : Instr) (f : Nat → Operand → Option Micro) : Option Micro :=
  match i.ops with
  | [.v _ n, a] => if same n i.ops then f n a else none
  | _ => none

/-- d, a, imm -/
def unI (i : Instr) (f : Nat → Operand → Nat → Option Micro) : Option Micro :=
  match i.ops with
  | [.v _ n, a, .imm v] => if same n i.ops then f n a (imm8 v) else none
  | _ => none

/-- d, a, b -/
def bin (i : Instr) (f : Nat → Operand → Operand → Operand → Option Micro) : Option Micro :=
  match i.ops with
  | [.v d n, .v a n', b] => if same n i.ops then
      (match b with | .imm _ => none | _ => f n (.v d n) (.v a n') b) else none
  | _ => none

/-- d, a, b, imm -/
def binI (i : Instr) (f : Nat → Operand → Operand → Operand → Nat → Option Micro) : Option Micro :=
  match i.ops with
  | [.v d n, .v a n', b, .imm v] => if same n i.ops then f n (.v d n) (.v a n') b (imm8 v) else none
  | _ => none

/-- Element by element. -/
def map2 (i : Instr) (w : Nat) (f : E → E → E) : Option Micro :=
  bin i fun _ _ a b => vec i w fun j => f (el a w j) (el b w j)

/-- The same, with the result `e` when both sources are one register. -/
def map2' (i : Instr) (w : Nat) (e : E) (f : E → E → E) : Option Micro :=
  bin i fun _ _ a b => vec i w fun j => if a = b then e else f (el a w j) (el b w j)

def isBcast (ops : List Operand) : Bool := (memOf ops).any (·.bcast)

/-- Width at which a bitwise operation is described: whole lanes unless a mask or broadcast is narrower. -/
def bitW (i : Instr) (w : Nat) : Nat := if i.mask = 0 ∧ !isBcast i.ops then 64 else w

def andn (a b : E) : E := .and a.not b

/-- An argument on which the truth table doesn't depend is replaced by 0. -/
def tern (imm : Nat) (a b c : E) : E :=
  .op (.tern imm) (if imm / 16 = imm % 16 then zero else a)
    (if (imm >>> 2) &&& 0x33 = imm &&& 0x33 then zero else b)
    (if (imm >>> 1) &&& 0x55 = imm &&& 0x55 then zero else c)

def ternlog (i : Instr) (w : Nat) : Option Micro :=
  binI i fun _ d a b imm => let w := bitW i w; vec i w fun j => tern imm (el d w j) (el a w j) (el b w j)

/-- Shifts by an immediate, or by the low lane of an xmm register or 16 bytes of memory. -/
def shift (i : Instr) (w : Nat) (o : Op) : Option Micro :=
  let sx := fun (e : E) => if o = .sar then e.sext w else e
  match i.ops with
  | [.v _ n, a, .imm v] => if same n i.ops then vec i w fun j => .op2 o (sx (el a w j)) (.nat (imm8 v)) else none
  | [.v d n, .v a n', c] =>
    if same n [.v d n, .v a n'] && same 128 [c] && !isBcast [c] then
      vec i w (fun j => .op2 o (sx (el (.v a n') w j)) (lane c 64 0)) (some 16) else none
  | _ => none

def shiftV (i : Instr) (w : Nat) (o : Op) : Option Micro :=
  map2 i w fun a b => .op2 o (if o = .sar then a.sext w else a) b

def mask (b : E) : E := .sub zero b
def eq (a b : E) : E := .op1 .eqz (.xor a b)
def lt (w : Nat) (signed : Bool) (a b : E) : E :=
  if signed then .op2 .lts (a.sext w) (b.sext w) else .op2 .ltu a b
def flip (b : E) : E := .xor b (.c 1)

/-- Writes one bit for each element to a mask register, under the mask. -/
def toK (i : Instr) (w : Nat) (f : E → E → E) : Option Micro :=
  match i.ops with
  | .k d :: .v a n :: b :: _ =>
    if same n i.ops.tail && !i.zero then
      let r := bits (n / w) fun j => f (el (.v a n) w j) (el b w j)
      some { acc := load [b] w (n / 8) 1,
             sets := [(Loc.k d, if i.mask = 0 then r else .and r (.reg (Loc.k i.mask)))] }
    else none
  | _ => none

/-- vpcmpeq and vpcmpgt: into a mask register or into a vector. -/
def cmp (i : Instr) (w : Nat) (onSame : E) (f : E → E → E) : Option Micro :=
  match i.ops with
  | [.k _, _, _] => toK i w f
  | _ => if i.mask = 0 then map2' i w onSame (fun a b => mask (f a b)) else none

def cmpI (i : Instr) (w : Nat) (signed : Bool) : Option Micro :=
  match i.ops with
  | [_, _, _, .imm v] => toK i w fun a b =>
    match v.toNat % 8 with
    | 0 => eq a b
    | 1 => lt w signed a b
    | 2 => flip (lt w signed b a)
    | 3 => zero
    | 4 => flip (eq a b)
    | 5 => flip (lt w signed a b)
    | 6 => lt w signed b a
    | _ => .c 1
  | _ => none

def testm (i : Instr) (w : Nat) (neg : Bool) : Option Micro :=
  match i.ops with
  | [_, _, _] => toK i w fun a b => let z := E.op1 .eqz (.and a b); if neg then z else flip z
  | _ => none

/-- vptest (`w = 0`: all bits), vtestpd, vtestps (sign bits). -/
def test (i : Instr) (m : W) : Option Micro :=
  un i fun n b =>
    let a := i.ops.headD b
    let all := fun (f : E → E → E) =>
      E.op1 .eqz (.and (orAll ((List.range (n / 64)).map fun l => f (lane a 64 l) (lane b 64 l))) (.c m))
    some { acc := load [b] 64 (n / 8) 1,
           sets := [(Loc.zf, all .and), (Loc.cf, all andn), (Loc.sf, zero), (Loc.of, zero)] }

def signBits (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [d, .v a n] =>
    let r := bits (n / w) fun j => (el (.v a n) w j).ext (w - 1) 1
    (match d with
     | .k k => some { sets := [(Loc.k k, r)] }
     | .r g b => if g < 16 ∧ (b = 32 ∨ b = 64) then some { sets := [(g, r)] } else none
     | _ => none)
  | _ => none

def maskToVec (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.v _ _, .k k] => vec i w fun j => mask (kbit k j)
  | _ => none

/-- Whole-register moves, loads and stores. -/
def move (i : Instr) (w : Nat) (aligned : Bool) : Option Micro :=
  let w := bitW i w
  match i.ops with
  | [.mem _, .v a n] => if same n i.ops then store i w (n / 8) (el (.v a n) w) aligned else none
  | _ => un i fun _ a => if isBcast [a] then none else vec i w (el a w) (aligned := aligned)

/-- A general register of 32 or 64 bits, or memory of `w` bits, as a source. -/
def scalar (o : Operand) (w : Nat) : Option E :=
  match o with
  | .r n b => if n < 16 ∧ b = max w 32 then some ((E.reg n).trunc w) else none
  | .mem m => if m.bcast then none else some (.m 0)
  | .v n 128 => some ((E.reg (Loc.v n 0)).trunc w)
  | _ => none

/-- vmovq, vmovd; the legacy forms leave the lanes above the second as they are. -/
def movScalar (i : Instr) (w : Nat) (legacy : Bool) : Option Micro :=
  match i.ops with
  | [.v d 128, s] => (match s with
      | .r _ b => if b = w then scalar s w else none
      | .v _ _ => if w = 64 then scalar s w else none      -- vmovd has no form from a vector register (but AVX10.2's)
      | _ => scalar s w).map fun e =>
      { acc := load [s] w (w / 8) 1,
        sets := if legacy then [(Loc.v d 0, e), (Loc.v d 1, zero)] else setLanes d 1 fun _ => e }
  | [.r d b, .v a 128] => if b = w then some { sets := [(d, (E.reg (Loc.v a 0)).trunc w)] } else none
  | [.mem _, .v a 128] => store i 64 (w / 8) fun _ => .reg (Loc.v a 0)
  | _ => none

/-- vmovlps/pd (`h = 0`), vmovhps/pd (`h = 1`). -/
def movHalf (i : Instr) (h : Nat) : Option Micro :=
  match i.ops with
  | [.mem _, .v a 128] => store i 64 8 fun _ => .reg (Loc.v a h)
  | [.v _ 128, .v a 128, .mem _] => vec i 64 (fun l => if l = h then .m 0 else .reg (Loc.v a l)) (some 8)
  | _ => none

def insertElem (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.v _ 128, .v a 128, s, .imm v] =>
    (match s with | .v _ _ => none | _ => scalar s w).bind fun e =>
      vec i w (fun j => if j = v.toNat % (128 / w) then e else el (.v a 128) w j) (some (w / 8))
  | _ => none

def extractElem (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.r d b, .v a 128, .imm v] =>
    if d < 16 ∧ (b = 64 ∨ b = max w 32) then some { sets := [(d, el (.v a 128) w (v.toNat % (128 / w)))] } else none
  | [.mem _, .v a 128, .imm v] => store i 64 (w / 8) fun _ => el (.v a 128) w (v.toNat % (128 / w))
  | _ => none

def broadcast (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.v _ _, s] => (scalar s w).bind fun e => vec i w (fun _ => e) (some (w / 8))
  | _ => none

/-- Repeats a block of `b` bits from memory. -/
def broadcastBlock (i : Instr) (w b : Nat) : Option Micro :=
  match i.ops with
  | [.v _ n, .mem m] => if m.bcast ∨ n ≤ b then none else vec i w (fun j => el (.mem m) w (j % (b / w))) (some (b / 8))
  | _ => none

def insertBlock (i : Instr) (w b : Nat) : Option Micro :=
  match i.ops with
  | [.v d n, .v a n', s, .imm v] =>
    if same n [.v d n, .v a n'] && same b [s] && b < n && !isBcast [s] then
      let w := bitW i w
      vec i w (fun j => if j / (b / w) = v.toNat % (n / b) then el s w (j % (b / w)) else el (.v a n) w j)
        (some (b / 8))
    else none
  | _ => none

def extractBlock (i : Instr) (w b : Nat) : Option Micro :=
  match i.ops with
  | [d, .v a n, .imm v] =>
    if same b [d] && b < n then
      let w := bitW i w
      let f := fun j => el (.v a n) w (v.toNat % (n / b) * (b / w) + j)
      match d with
      | .mem _ => store i w (b / 8) f
      | _ => vec i w f
    else none
  | _ => none

/-- Widening moves from `s` to `w` bits. -/
def widen (i : Instr) (s w : Nat) (signed : Bool) : Option Micro :=
  match i.ops with
  | [.v _ n, a] =>
    if same (max 128 (n * s / w)) [a] && !isBcast [a] then
      vec i w (fun j => if signed then (el a s j).sext s else el a s j) (some (n * s / w / 8))
    else none
  | _ => none

def blendI (i : Instr) (w : Nat) : Option Micro :=
  binI i fun _ _ a b imm => vec i w fun j => if imm.testBit (j % 8) then el b w j else el a w j

def blendV (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.v _ n, a, b, .v c n'] =>
    if same n i.ops then vec i w fun j => .mux ((el (.v c n') w j).ext (w - 1) 1) (el b w j) (el a w j) else none
  | _ => none

/-- vpblendm: the mask chooses between the sources. -/
def blendM (i : Instr) (w : Nat) : Option Micro :=
  bin i fun _ _ a b =>
    vec { i with mask := 0 } w fun j =>
      if i.mask = 0 then el b w j
      else .mux (kbit i.mask j) (el b w j) (if i.zero then zero else el a w j)

/-- Interleaves the low (`h = 0`) or high (`h = 1`) halves of each 128 bits. -/
def unpack (i : Instr) (w h : Nat) : Option Micro :=
  bin i fun _ _ a b => vec i w fun j =>
    let per := 128 / w
    el (if j % 2 = 0 then a else b) w (j / per * per + h * (per / 2) + j % per / 2)

/-- Signed elements of `2 w` bits, saturated to unsigned ones of `w` bits; the first source in the low half of each 128 bits. -/
def packUs (i : Instr) (w : Nat) : Option Micro :=
  bin i fun _ _ a b => if isBcast i.ops then none else vec i w fun j =>
    let per := 64 / w
    let x := el (if j / per % 2 = 0 then a else b) (2 * w) (j / (2 * per) * per + j % per)
    .mux (x.ext (2 * w - 1) 1) zero (.mux (x.ext w (w - 1)) ones x)

/-- Signed elements of `2 w` bits, saturated to signed ones of `w` bits; the first source in the low half of each 128 bits. -/
def packSs (i : Instr) (w : Nat) : Option Micro :=
  bin i fun _ _ a b => if isBcast i.ops then none else vec i w fun j =>
    let per := 64 / w
    let x := el (if j / per % 2 = 0 then a else b) (2 * w) (j / (2 * per) * per + j % per)
    let lo : E := .c (BitVec.ofNat 64 (2 ^ (2 * w) - 2 ^ (w - 1)))      -- -2^(w-1) in 2 w bits
    let hi : E := .c (BitVec.ofNat 64 (2 ^ (w - 1) - 1))
    .mux (lt (2 * w) true x lo) (.c (BitVec.ofNat 64 (2 ^ (w - 1)))) (.mux (lt (2 * w) true hi x) hi x)

def shufb (i : Instr) : Option Micro :=
  bin i fun _ _ a b => vec i 8 fun j =>
    let c := lane b 64 (j / 8)
    .mux (c.ext (j % 8 * 8 + 7) 1) zero (pick ((table a 8).drop (j / 16 * 2) |>.take 2) 8 c (j % 8 * 8) 4)

/-- Two bits of the immediate choose each of four elements in a group. -/
def shuf4 (i : Instr) (w : Nat) : Option Micro :=
  unI i fun _ a imm => vec i w fun j => el a w (j / 4 * 4 + (imm >>> (2 * (j % 4))) % 4)

def alignElems (i : Instr) (w : Nat) : Option Micro :=
  binI i fun n _ a b imm => vec i w fun j =>
    let t := j + imm % (n / w)
    if t < n / w then el b w t else el a w (t - n / w)

def alignBytes (i : Instr) : Option Micro :=
  binI i fun _ _ a b imm => vec i 8 fun j =>
    let t := j % 16 + imm
    if t < 16 then el b 8 (j / 16 * 16 + t) else if t < 32 then el a 8 (j / 16 * 16 + t - 16) else zero

def shiftBytes (i : Instr) (left : Bool) : Option Micro :=
  unI i fun _ a imm => vec i 8 fun j =>
    if left then (if imm ≤ j % 16 then el a 8 (j - imm) else zero)
    else (if j % 16 + imm < 16 then el a 8 (j + imm) else zero)

def perm2x128 (i : Instr) : Option Micro :=
  binI i fun n _ a b imm => if n ≠ 256 then none else vec i 64 fun l =>
    let c := imm >>> (4 * (l / 2))
    if c.testBit 3 then zero else lane (if c.testBit 1 then b else a) 64 (c % 2 * 2 + l % 2)

/-- vshufi64x2 and the like: blocks of 128 bits, the lower half from the first source. -/
def shufBlocks (i : Instr) (w : Nat) : Option Micro :=
  binI i fun n _ a b imm => if n = 128 then none else vec i w fun j =>
    let per := 128 / w
    let t := j / per
    let s := if n = 256 then (imm >>> t) % 2 else (imm >>> (2 * t)) % 4
    el (if t < n / 256 then a else b) w (s * per + j % per)

def noNarrowBcast (i : Instr) (w : Nat) (μ : Option Micro) : Option Micro :=
  if w < 64 ∧ isBcast i.ops then none else μ

/-- vpermb/w/d/q with the indices in the first source. -/
def permV (i : Instr) (w : Nat) : Option Micro :=
  noNarrowBcast i w <| bin i fun n _ x t => if n = 128 ∧ 32 ≤ w then none else vec i w fun j =>
    pick (table t (n / 64)) w (lane x w (j * w / 64)) (j * w % 64) (n / w).log2

def permQ (i : Instr) : Option Micro :=
  match i.ops with
  | [_, _, .imm _] => if width (i.ops.headD default) = 128 then none else shuf4 i 64
  | _ => permV i 64

/-- Two tables; the indices are in the destination (`vpermi2`) or in the first source (`vpermt2`). -/
def perm2 (i : Instr) (w : Nat) (idxInDest : Bool) : Option Micro :=
  noNarrowBcast i w <| bin i fun n d a b => vec i w fun j =>
    let x := if idxInDest then d else a
    let t := if idxInDest then a else d
    pick (table t (n / 64) ++ table b (n / 64)) w (lane x w (j * w / 64)) (j * w % 64) ((n / w).log2 + 1)

/-! ### Mask registers -/

def kreg (n : Nat) : E := .reg (Loc.k n)

def kbin (i : Instr) (w : Nat) (onSame : Option E) (f : E → E → E) : Option Micro :=
  match i.ops with
  | [.k d, .k a, .k b] =>
    let r := match onSame with
      | some e => if a = b then e else f (kreg a) (kreg b)
      | none => f (kreg a) (kreg b)
    some { sets := [(Loc.k d, r.trunc w)] }
  | _ => none

def knot (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.k d, .k a] => some { sets := [(Loc.k d, (kreg a).not.trunc w)] }
  | _ => none

def kshift (i : Instr) (w : Nat) (left : Bool) : Option Micro :=
  match i.ops with
  | [.k d, .k a, .imm v] =>
    some { sets := [(Loc.k d, if left then ((kreg a).shl (imm8 v)).trunc w else ((kreg a).trunc w).shr (imm8 v))] }
  | _ => none

def kmov (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.k d, .k a] => some { sets := [(Loc.k d, (kreg a).trunc w)] }
  | [.k d, .r a b] => if b = max w 32 then some { sets := [(Loc.k d, (E.reg a).trunc w)] } else none
  | [.r d b, .k a] => if b = max w 32 then some { sets := [(d, (kreg a).trunc w)] } else none
  | [.k d, .mem m] => some { acc := load [.mem m] w (w / 8) 1, sets := [(Loc.k d, .m 0)] }
  | [.mem _, .k a] => store i 64 (w / 8) fun _ => kreg a
  | _ => none

def kortest (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.k a, .k b] =>
    let r := (kreg a).or (kreg b)
    some { sets := [(Loc.zf, .op1 .eqz (r.trunc w)), (Loc.cf, .op1 .eqz (r.not.trunc w)), (Loc.sf, zero), (Loc.of, zero)] }
  | _ => none

/-! ### Legacy SSE: two operands, lanes above the second are kept -/

def sseMove (i : Instr) (aligned : Bool) : Option Micro :=
  match i.ops with
  | [.mem _, .v a 128] => store i 64 16 (lane (.v a 128) 64) aligned
  | [.v d 128, a] => if same 128 [a] then
      some { acc := load [a] 64 16 (if aligned then 16 else 1), sets := [(Loc.v d 0, lane a 64 0), (Loc.v d 1, lane a 64 1)] }
    else none
  | _ => none

def sse2 (i : Instr) (onSame : Option E) (f : E → E → E) : Option Micro :=
  match i.ops with
  | [.v d 128, a] => if same 128 [a] then
      let g := fun l => match onSame with
        | some e => if a = .v d 128 then e else f (.reg (Loc.v d l)) (lane a 64 l)
        | none => f (.reg (Loc.v d l)) (lane a 64 l)
      some { acc := load [a] 64 16 16, sets := [(Loc.v d 0, g 0), (Loc.v d 1, g 1)] }
    else none
  | _ => none

/-! ### MXCSR and floating point -/

def ldmxcsr (i : Instr) : Option Micro :=
  match i.ops with
  | [.mem m] => some { acc := load [.mem m] 32 4 1, sets := [(Loc.mxcsr, .m 0)], require := [.op1 .eqz ((E.m 0).ext 16 16)] }
  | _ => none

def stmxcsr (i : Instr) : Option Micro :=
  match i.ops with
  | [.mem _] => store i 64 4 fun _ => (E.reg Loc.mxcsr).ext 0 16
  | _ => none

/-- Nonzero if the floating-point operation of a lane meets zeros and normal numbers only. -/
def plain : E → Option E
  | .op (.fma np nc) a b c => some (.op (.fmaOk np nc) a b c)
  | .op (.freduce m) a b c => some (.op (.freduceOk m) a b c)
  | .op .cvtF2I a b c => some (.op .cvtF2IOk a b c)
  | .op .mux k x _ => (plain x).map fun e => .mux k e (.c 1)
  | _ => none

def fp (μ : Option Micro) : Option Micro :=
  μ.map fun μ => { μ with require := eq ((E.reg Loc.mxcsr).ext 0 16) (.c 0x1fbf) :: μ.sets.filterMap (plain ·.2) }

def one : E := .c 0x3ff0000000000000
def negZero : E := .c 0x8000000000000000
def fadd (a b : E) : E := .op (.fma false false) a one b
def fsub (a b : E) : E := .op (.fma false true) a one b
def fmul (a b : E) : E := .op (.fma false false) a b negZero

/-- Scalar forms: lane 0 is computed, lane 1 comes from `hi`. -/
def sd (i : Instr) (f : E → E → E → E) (hiFromDest : Bool) : Option Micro :=
  if i.mask ≠ 0 ∨ isBcast i.ops then none else
  bin i fun n d a b => if n ≠ 128 then none else
    vec i 64 (fun l => if l = 0 then f (lane d 64 0) (lane a 64 0) (lane b 64 0)
      else lane (if hiFromDest then d else a) 64 1) (some 8)

/-- The digits of the mnemonic (132, 213, 231) order the operands. -/
def fmaOrd (ord : Nat) (np nc : Bool) (d a b : E) : E :=
  if ord = 132 then .op (.fma np nc) d b a else if ord = 213 then .op (.fma np nc) a d b else .op (.fma np nc) a b d

def fmaP (i : Instr) (ord : Nat) (np nc : Bool) : Option Micro :=
  fp <| bin i fun _ d a b => vec i 64 fun l => fmaOrd ord np nc (lane d 64 l) (lane a 64 l) (lane b 64 l)

def fmaS (i : Instr) (ord : Nat) (np nc : Bool) : Option Micro := fp <| sd i (fmaOrd ord np nc) true

def madd52 (i : Instr) (o : Op) : Option Micro :=
  bin i fun _ d a b => vec i 64 fun l => .add (lane d 64 l) (.op2 o (lane a 64 l) (lane b 64 l))

def prefetch (i : Instr) : Option Micro :=
  match i.ops with
  | [.mem _] => some {}
  | _ => none

/-! ### Products of short elements, saturation, compression -/

/-- The product of two signed elements of `w` bits. -/
def smul (w : Nat) (a b : E) : E := .op2 .mul (a.sext w) (b.sext w)

/-- A signed word, saturated to a signed element of `w` bits. -/
def satS (w : Nat) (x : E) : E :=
  let lo : E := .c (BitVec.ofInt 64 (-2 ^ (w - 1)))
  let hi : E := .nat (2 ^ (w - 1) - 1)
  .mux (.op2 .lts x lo) lo (.mux (.op2 .lts hi x) hi x)

def minmax (i : Instr) (w : Nat) (signed larger : Bool) : Option Micro :=
  map2 i w fun a b => if larger then .mux (lt w signed a b) b a else .mux (lt w signed a b) a b

/-- Element `j` of `w` bits is the sum of `f` over the `w / s` pairs of elements of `s` bits that lie in it. -/
def dot (a b : Operand) (s w j : Nat) (f : E → E → E) : E :=
  let term := fun t => f ((el a w j).ext (t * s) s) ((el b w j).ext (t * s) s)
  (List.range (w / s - 1)).foldl (fun acc t => acc.add (term (t + 1))) (term 0)

/-- An unsigned byte times a signed one. -/
def usmul (a b : E) : E := .op2 .mul a (b.sext 8)

/-- The `w` bits of `a` rotated to the left by `c` modulo `w`. -/
def rot (w : Nat) (a c : E) : E :=
  let k := c.ext 0 w.log2
  (E.op2 .shl a k).or (.op2 .shr a ((E.nat w).sub k))

/-- The elements whose mask bit is set move down, in order: element `j` comes from the place of the set bit number `j`.
Between registers. -/
def compress (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [.v d m, .v a n] =>
    if i.mask = 0 ∨ !same n i.ops then none else
    let k := (kreg i.mask).trunc (n / w)
    let f := fun j =>
      let place := E.op2 .pdep (.nat (2 ^ j)) k      -- zero if fewer bits are set
      E.mux place (pick (table (.v a n) (n / 64)) w (.op1 .tzcnt place) 0 (n / w).log2) (if i.zero then zero else el (.v d m) w j)
    some { sets := setLanes d (n / 64) (pack w f) }
  | _ => none

/-- The low `w` bits of the second source, and above them those of the first. -/
def kunpack (i : Instr) (w : Nat) : Option Micro :=
  kbin i (2 * w) none fun a b => ((a.trunc w).shl w).or (b.trunc w)

/-- The low halves of the elements of 2 w bits of a ymm or zmm register, to a register or to memory. -/
def narrow (i : Instr) (w : Nat) : Option Micro :=
  match i.ops with
  | [d, .v a n] =>
    if !same (n / 2) [d] || !same n [.v a n] then none else
    match d with
    | .mem _ => store i w (n / 16) (el (.v a n) (2 * w))
    | _ => vec i w (el (.v a n) (2 * w))
  | _ => none

/-! ### AES and products without carries, in each 128 bits; no mask, no broadcast -/

def unmasked (i : Instr) (μ : Option Micro) : Option Micro := if i.mask ≠ 0 ∨ isBcast i.ops then none else μ

/-- One round on the first source, then the second source is added; the last round has no MixColumns. -/
def aes (i : Instr) (inv last : Bool) : Option Micro :=
  unmasked i <| bin i fun _ _ a b => vec i 32 fun j =>
    let x := E.aesColumn inv (fun k => el a 8 (j / 4 * 16 + k)) (j % 4)
    .xor (if last then x else .op1 (.mixColumn inv) x) (el b 32 j)

def aesimc (i : Instr) : Option Micro :=
  unmasked i <| un i fun n a => if n ≠ 128 then none else vec i 32 fun j => .op1 (.mixColumn true) (el a 32 j)

def clmul (i : Instr) : Option Micro :=
  unmasked i <| binI i fun _ _ a b imm => vec i 64 fun l =>
    .op2 (if l % 2 = 0 then .clmulLo else .clmulHi) (lane a 64 (l / 2 * 2 + imm % 2)) (lane b 64 (l / 2 * 2 + imm / 16 % 2))

/-- A legacy form from its VEX form f: xmm0 to xmm15, memory aligned, lanes above the second kept.  With twice the destination is the first source too. -/
def sse (i : Instr) (twice : Bool) (f : Instr → Option Micro) : Option Micro :=
  match i.ops with
  | .v d 128 :: r =>
    if i.mask ≠ 0 ∨ isBcast r ∨ i.ops.any (fun | .v n _ => 16 ≤ n | _ => false) then none else
    (f { i with ops := if twice then .v d 128 :: i.ops else i.ops }).map fun μ =>
      { μ with sets := μ.sets.take 2, acc := μ.acc.map ({ · with align := 16 }) }
  | _ => none

end Vec

open Vec in
def semV (m : VMn) (i : Instr) : Option Micro :=
  match m with
  | .kandb => kbin i 8 none .and | .kandw => kbin i 16 none .and | .kandd => kbin i 32 none .and | .kandq => kbin i 64 none .and
  | .kandnb => kbin i 8 none andn | .kandnw => kbin i 16 none andn | .kandnd => kbin i 32 none andn | .kandnq => kbin i 64 none andn
  | .korb => kbin i 8 none .or | .korw => kbin i 16 none .or | .kord => kbin i 32 none .or | .korq => kbin i 64 none .or
  | .kxorb => kbin i 8 (some zero) .xor | .kxorw => kbin i 16 (some zero) .xor
  | .kxord => kbin i 32 (some zero) .xor | .kxorq => kbin i 64 (some zero) .xor
  | .kxnorb => kbin i 8 (some ones) fun a b => (a.xor b).not | .kxnorw => kbin i 16 (some ones) fun a b => (a.xor b).not
  | .kxnord => kbin i 32 (some ones) fun a b => (a.xor b).not | .kxnorq => kbin i 64 (some ones) fun a b => (a.xor b).not
  | .knotb => knot i 8 | .knotw => knot i 16 | .knotd => knot i 32 | .knotq => knot i 64
  | .kmovb => kmov i 8 | .kmovw => kmov i 16 | .kmovd => kmov i 32 | .kmovq => kmov i 64
  | .kshiftlb => kshift i 8 true | .kshiftlw => kshift i 16 true | .kshiftld => kshift i 32 true | .kshiftlq => kshift i 64 true
  | .kshiftrb => kshift i 8 false | .kshiftrw => kshift i 16 false | .kshiftrd => kshift i 32 false | .kshiftrq => kshift i 64 false
  | .kortestb => kortest i 8 | .kortestw => kortest i 16 | .kortestd => kortest i 32 | .kortestq => kortest i 64
  | .movdqa | .movaps => sseMove i true
  | .movdqu | .movups => sseMove i false
  | .movq => movScalar i 64 true | .movd => movScalar i 32 true
  | .pxor | .xorps => sse2 i (some zero) .xor
  | .pand => sse2 i none .and | .pandn => sse2 i none andn | .por => sse2 i none .or
  | .prefetcht0 | .prefetcht1 | .prefetcht2 | .prefetchnta | .prefetchw => prefetch i
  | .vzeroupper => some { sets := (List.range 16).flatMap fun r => (List.range 6).map fun l => (Loc.v r (l + 2), zero) }
  | .vzeroall => some { sets := (List.range 16).flatMap fun r => setLanes r 0 fun _ => zero }
  | .ldmxcsr | .vldmxcsr => ldmxcsr i
  | .stmxcsr | .vstmxcsr => stmxcsr i
  | .vmovdqa | .vmovdqa64 | .vmovapd => move i 64 true
  | .vmovdqa32 | .vmovaps => move i 32 true
  | .vmovdqu | .vmovdqu64 | .vmovupd => move i 64 false
  | .vmovdqu32 | .vmovups => move i 32 false
  | .vmovdqu16 => move i 16 false | .vmovdqu8 => move i 8 false
  | .vmovq => movScalar i 64 false | .vmovd => movScalar i 32 false
  | .movsd => match i.ops with
    | [.v d 128, .v s 128] => unmasked i (some { sets := [(Loc.v d 0, .reg (Loc.v s 0)),
        (Loc.v d 1, .reg (Loc.v d 1))] })
    | _ => none
  | .vmovsd => if (memOf i.ops).isSome ∧ i.mask = 0 then movScalar i 64 false else none
  | .vmovhps | .vmovhpd => movHalf i 1
  | .vmovlps | .vmovlpd => movHalf i 0
  | .vmovhlps => bin i fun n _ a b => if n ≠ 128 then none else vec i 64 fun l => lane (if l = 0 then b else a) 64 1
  | .vmovlhps => bin i fun n _ a b => if n ≠ 128 then none else vec i 64 fun l => lane (if l = 0 then a else b) 64 0
  | .vmovddup => un i fun n a => vec i 64 (fun l => lane a 64 (l / 2 * 2)) (if n = 128 then some 8 else none)
  | .vmovshdup => un i fun _ a => vec i 32 fun j => el a 32 (j / 2 * 2 + 1)
  | .vmovsldup => un i fun _ a => vec i 32 fun j => el a 32 (j / 2 * 2)
  | .vpinsrb => insertElem i 8 | .vpinsrw => insertElem i 16 | .vpinsrd => insertElem i 32 | .vpinsrq => insertElem i 64
  | .vpextrb => extractElem i 8 | .vpextrw => extractElem i 16 | .vpextrd => extractElem i 32 | .vpextrq => extractElem i 64
  | .vpbroadcastb => broadcast i 8 | .vpbroadcastw => broadcast i 16
  | .vpbroadcastd | .vbroadcastss => broadcast i 32
  | .vpbroadcastq | .vbroadcastsd => broadcast i 64
  | .vbroadcasti128 | .vbroadcastf128 | .vbroadcasti64x2 | .vbroadcastf64x2 => broadcastBlock i 64 128
  | .vbroadcasti32x4 | .vbroadcastf32x4 => broadcastBlock i (bitW i 32) 128
  | .vbroadcasti64x4 | .vbroadcastf64x4 => broadcastBlock i 64 256
  | .vinserti128 | .vinsertf128 | .vinserti64x2 | .vinsertf64x2 => insertBlock i 64 128
  | .vinserti32x4 | .vinsertf32x4 => insertBlock i 32 128
  | .vinserti64x4 | .vinsertf64x4 => insertBlock i 64 256
  | .vextracti128 | .vextractf128 | .vextracti64x2 | .vextractf64x2 => extractBlock i 64 128
  | .vextracti32x4 | .vextractf32x4 => extractBlock i 32 128
  | .vextracti64x4 | .vextractf64x4 => extractBlock i 64 256
  | .vpaddb => map2 i 8 .add | .vpaddw => map2 i 16 .add | .vpaddd => map2 i 32 .add | .vpaddq => map2 i 64 .add
  | .vpsubb => map2' i 8 zero .sub | .vpsubw => map2' i 16 zero .sub
  | .vpsubd => map2' i 32 zero .sub | .vpsubq => map2' i 64 zero .sub
  | .vpaddusb => map2 i 8 fun a b => .mux ((a.add b).ext 8 1) (.c 255) (a.add b)
  | .vpsubusb => map2 i 8 fun a b => .mux (.op2 .ltu a b) zero (a.sub b)
  | .vpminub => map2 i 8 fun a b => .mux (.op2 .ltu a b) a b
  | .vpmaxub => map2 i 8 fun a b => .mux (.op2 .ltu a b) b a
  | .vpminud => map2 i 32 fun a b => .mux (.op2 .ltu a b) a b
  | .vpminuq => map2 i 64 fun a b => .mux (.op2 .ltu a b) a b
  | .vpmaxud => map2 i 32 fun a b => .mux (.op2 .ltu a b) b a
  | .vpmaxuq => map2 i 64 fun a b => .mux (.op2 .ltu a b) b a
  | .vpminsd => map2 i 32 fun a b => .mux (lt 32 true a b) a b
  | .vpminsq => map2 i 64 fun a b => .mux (lt 64 true a b) a b
  | .vpmaxsd => map2 i 32 fun a b => .mux (lt 32 true a b) b a
  | .vpmaxsq => map2 i 64 fun a b => .mux (lt 64 true a b) b a
  | .vpackuswb => packUs i 8 | .vpackusdw => packUs i 16 | .vpacksswb => packSs i 8
  | .vpmaxsw => map2 i 16 fun a b => .mux (lt 16 true a b) b a
  | .vpabsb => un i fun _ a => vec i 8 fun j => .mux ((el a 8 j).ext 7 1) (zero.sub (el a 8 j)) (el a 8 j)
  | .vpsignb => map2 i 8 fun a b => .mux b (.mux (b.ext 7 1) (zero.sub a) a) zero
  | .vpsignw => map2 i 16 fun a b => .mux b (.mux (b.ext 15 1) (zero.sub a) a) zero
  | .vpsignd => map2 i 32 fun a b => .mux b (.mux (b.ext 31 1) (zero.sub a) a) zero
  | .vpabsd => un i fun _ a => vec i 32 fun j => .mux ((el a 32 j).ext 31 1) (zero.sub (el a 32 j)) (el a 32 j)
  | .vpabsq => un i fun _ a => vec i 64 fun j => .mux ((el a 64 j).ext 63 1) (zero.sub (el a 64 j)) (el a 64 j)
  | .vpmuludq => map2 i 64 (.op2 .mul32u) | .vpmuldq => map2 i 64 (.op2 .mul32s)
  | .vpmullq => map2 i 64 (.op2 .mul) | .vpmulld => map2 i 32 (.op2 .mul)
  | .vpmadd52luq => madd52 i .mul52lo | .vpmadd52huq => madd52 i .mul52hi
  | .vpand | .vpandq | .vandpd => map2 i 64 .and
  | .vpandd | .vandps => map2 i (bitW i 32) .and
  | .vpandn | .vpandnq | .vandnpd => map2' i 64 zero andn
  | .vpandnd | .vandnps => map2' i (bitW i 32) zero andn
  | .vpor | .vporq | .vorpd => map2 i 64 .or
  | .vpord | .vorps => map2 i (bitW i 32) .or
  | .vpxor | .vpxorq | .vxorpd => map2' i 64 zero .xor
  | .vpxord | .vxorps => map2' i (bitW i 32) zero .xor
  | .vpternlogd => ternlog i 32 | .vpternlogq => ternlog i 64
  | .vpsllw => shift i 16 .shl | .vpslld => shift i 32 .shl | .vpsllq => shift i 64 .shl
  | .vpsrlw => shift i 16 .shr | .vpsrld => shift i 32 .shr | .vpsrlq => shift i 64 .shr
  | .vpsraw => shift i 16 .sar | .vpsrad => shift i 32 .sar | .vpsraq => shift i 64 .sar
  | .vpsllvd => shiftV i 32 .shl | .vpsllvq => shiftV i 64 .shl
  | .vpsrlvd => shiftV i 32 .shr | .vpsrlvq => shiftV i 64 .shr
  | .vpsravd => shiftV i 32 .sar | .vpsravq => shiftV i 64 .sar
  | .vprolq => unI i fun _ a imm => vec i 64 fun l => .op2 .rol (lane a 64 l) (.nat imm)
  | .vprorq => unI i fun _ a imm => vec i 64 fun l => .op2 .rol (lane a 64 l) (.nat (64 - imm % 64))
  | .vprolvq => map2 i 64 (.op2 .rol)
  | .vprorvq => map2 i 64 fun a b => .op2 .rol a (zero.sub b)
  | .vpshldq => binI i fun _ _ a b imm => vec i 64 fun l =>
      ((lane a 64 l).shl (imm % 64)).or ((lane b 64 l).shr (64 - imm % 64))
  | .vpshrdq => binI i fun _ _ a b imm => vec i 64 fun l =>
      ((lane a 64 l).shr (imm % 64)).or ((lane b 64 l).shl (64 - imm % 64))
  -- the destination and the first source as one word of 128 bits, shifted by the low six bits of the second source
  | .vpshldvq => bin i fun _ d a b => vec i 64 fun l =>
      let c := (lane b 64 l).ext 0 6
      (E.op2 .shl (lane d 64 l) c).or (E.op2 .shr (lane a 64 l) ((E.c 64).sub c))
  | .vpshrdvq => bin i fun _ d a b => vec i 64 fun l =>
      let c := (lane b 64 l).ext 0 6
      (E.op2 .shr (lane d 64 l) c).or (E.op2 .shl (lane a 64 l) ((E.c 64).sub c))
  | .vpslldq => shiftBytes i true | .vpsrldq => shiftBytes i false
  | .vpcmpeqb => cmp i 8 ones eq | .vpcmpeqw => cmp i 16 ones eq | .vpcmpeqd => cmp i 32 ones eq | .vpcmpeqq => cmp i 64 ones eq
  | .vpcmpgtb => cmp i 8 zero fun a b => lt 8 true b a | .vpcmpgtw => cmp i 16 zero fun a b => lt 16 true b a
  | .vpcmpgtd => cmp i 32 zero fun a b => lt 32 true b a | .vpcmpgtq => cmp i 64 zero fun a b => lt 64 true b a
  | .vpcmpb => cmpI i 8 true | .vpcmpw => cmpI i 16 true | .vpcmpd => cmpI i 32 true | .vpcmpq => cmpI i 64 true
  | .vpcmpub => cmpI i 8 false | .vpcmpuw => cmpI i 16 false | .vpcmpud => cmpI i 32 false | .vpcmpuq => cmpI i 64 false
  | .vptestmb => testm i 8 false | .vptestmw => testm i 16 false | .vptestmd => testm i 32 false | .vptestmq => testm i 64 false
  | .vptestnmb => testm i 8 true | .vptestnmw => testm i 16 true | .vptestnmd => testm i 32 true | .vptestnmq => testm i 64 true
  | .vptest => test i (BitVec.allOnes 64) | .vtestpd => test i 0x8000000000000000 | .vtestps => test i 0x8000000080000000
  | .vpmovb2m | .vpmovmskb => signBits i 8
  | .vpmovw2m => signBits i 16
  | .vpmovd2m | .vmovmskps => signBits i 32
  | .vpmovq2m | .vmovmskpd => signBits i 64
  | .vpmovm2b => maskToVec i 8 | .vpmovm2w => maskToVec i 16 | .vpmovm2d => maskToVec i 32 | .vpmovm2q => maskToVec i 64
  | .vpmovzxbw => widen i 8 16 false | .vpmovzxbd => widen i 8 32 false | .vpmovzxbq => widen i 8 64 false
  | .vpmovzxwd => widen i 16 32 false | .vpmovzxwq => widen i 16 64 false | .vpmovzxdq => widen i 32 64 false
  | .vpmovsxbw => widen i 8 16 true | .vpmovsxbd => widen i 8 32 true | .vpmovsxbq => widen i 8 64 true
  | .vpmovsxwd => widen i 16 32 true | .vpmovsxwq => widen i 16 64 true | .vpmovsxdq => widen i 32 64 true
  | .vpblendd | .vblendps => blendI i 32
  | .vpblendw => blendI i 16
  | .vblendpd => blendI i 64
  | .vpblendvb => blendV i 8 | .vblendvpd => blendV i 64 | .vblendvps => blendV i 32
  | .vpblendmb => blendM i 8 | .vpblendmw => blendM i 16
  | .vpblendmd | .vblendmps => blendM i 32
  | .vpblendmq | .vblendmpd => blendM i 64
  | .vpunpcklbw => unpack i 8 0 | .vpunpckhbw => unpack i 8 1 | .vpunpcklwd => unpack i 16 0 | .vpunpckhwd => unpack i 16 1
  | .vpunpckldq | .vunpcklps => unpack i 32 0
  | .vpunpckhdq | .vunpckhps => unpack i 32 1
  | .vpunpcklqdq | .vunpcklpd => unpack i 64 0
  | .vpunpckhqdq | .vunpckhpd => unpack i 64 1
  | .vpshufb => shufb i
  | .vpshufd => shuf4 i 32
  | .vshufpd => binI i fun _ _ a b imm => vec i 64 fun l =>
      lane (if l % 2 = 0 then a else b) 64 (l / 2 * 2 + (imm >>> l) % 2)
  | .vshufps => binI i fun _ _ a b imm => vec i 32 fun j =>
      el (if j % 4 < 2 then a else b) 32 (j / 4 * 4 + (imm >>> (2 * (j % 4))) % 4)
  | .vpermilpd => unI i fun _ a imm => vec i 64 fun l => lane a 64 (l / 2 * 2 + (imm >>> l) % 2)
  | .vpermilps => shuf4 i 32
  | .vpalignr => alignBytes i
  | .valignd => alignElems i 32 | .valignq => alignElems i 64
  | .vperm2i128 | .vperm2f128 => perm2x128 i
  | .vshufi64x2 | .vshuff64x2 => shufBlocks i 64
  | .vshufi32x4 | .vshuff32x4 => shufBlocks i 32
  | .vpermb => permV i 8 | .vpermw => permV i 16
  | .vpermd | .vpermps => permV i 32
  | .vpermq | .vpermpd => permQ i
  | .vpermi2b => perm2 i 8 true | .vpermi2w => perm2 i 16 true
  | .vpermi2d | .vpermi2ps => perm2 i 32 true
  | .vpermi2q | .vpermi2pd => perm2 i 64 true
  | .vpermt2b => perm2 i 8 false | .vpermt2w => perm2 i 16 false
  | .vpermt2d | .vpermt2ps => perm2 i 32 false
  | .vpermt2q | .vpermt2pd => perm2 i 64 false
  | .vpmultishiftqb => bin i fun n _ c a => vec i 8 (size := some (if isBcast i.ops then 8 else n / 8)) fun j =>
      .op2 .rol (lane a 64 (j / 8)) (zero.sub ((lane c 64 (j / 8)).ext (j % 8 * 8) 6))
  | .vgf2p8affineqb => binI i fun n _ x a imm => vec i 8 (size := some (if isBcast i.ops then 8 else n / 8)) fun j =>
      -- bit t is the parity of (byte 7 - t of the matrix's lane) and (byte j of x), plus bit t of the immediate
      bits 8 fun t => (List.range 8).foldl (init := .nat ((imm >>> t) % 2)) fun acc b =>
        acc.xor (.and ((lane a 64 (j / 8)).ext (8 * (7 - t) + b) 1) ((lane x 64 (j / 8)).ext (j % 8 * 8 + b) 1))
  | .vpexpandq => un i fun n a => if i.mask = 0 ∨ (memOf i.ops).isSome then none else
      vec i 64 fun l => .sel (.op1 .popcnt ((kreg i.mask).ext 0 l)) (table a (n / 64))
  | .vaddpd => fp (map2 i 64 fadd) | .vsubpd => fp (map2 i 64 fsub) | .vmulpd => fp (map2 i 64 fmul)
  | .vaddsd => fp (sd i (fun _ => fadd) false) | .vsubsd => fp (sd i (fun _ => fsub) false)
  | .vmulsd => fp (sd i (fun _ => fmul) false)
  | .vcvtqq2pd => fp <| un i fun _ a => vec i 64 fun l => .op1 .cvtI2F (lane a 64 l)
  | .vcvtpd2qq => fp <| un i fun _ a => vec i 64 fun l => .op1 .cvtF2I (lane a 64 l)
  | .vreducepd => fp <| unI i fun _ a imm =>
      if imm % 4 = 0 ∨ imm.testBit 2 then vec i 64 fun l => .op1 (.freduce (imm / 16)) (lane a 64 l) else none
  | .vfmadd132pd => fmaP i 132 false false | .vfmadd213pd => fmaP i 213 false false | .vfmadd231pd => fmaP i 231 false false
  | .vfmsub132pd => fmaP i 132 false true | .vfmsub213pd => fmaP i 213 false true | .vfmsub231pd => fmaP i 231 false true
  | .vfnmadd132pd => fmaP i 132 true false | .vfnmadd213pd => fmaP i 213 true false | .vfnmadd231pd => fmaP i 231 true false
  | .vfnmsub132pd => fmaP i 132 true true | .vfnmsub213pd => fmaP i 213 true true | .vfnmsub231pd => fmaP i 231 true true
  | .vfmadd132sd => fmaS i 132 false false | .vfmadd213sd => fmaS i 213 false false | .vfmadd231sd => fmaS i 231 false false
  | .vfmsub132sd => fmaS i 132 false true | .vfmsub213sd => fmaS i 213 false true | .vfmsub231sd => fmaS i 231 false true
  | .vfnmadd132sd => fmaS i 132 true false | .vfnmadd213sd => fmaS i 213 true false | .vfnmadd231sd => fmaS i 231 true false
  | .vfnmsub132sd => fmaS i 132 true true | .vfnmsub213sd => fmaS i 213 true true | .vfnmsub231sd => fmaS i 231 true true
  | .vpmullw => map2 i 16 (.op2 .mul)
  | .vpmulhw => map2 i 16 fun a b => (smul 16 a b).ext 16 16
  | .vpmulhuw => map2 i 16 fun a b => (E.op2 .mul a b).ext 16 16
  -- the manual adds 1 to the product shifted by 14 and takes bits 16 to 1
  | .vpmulhrsw => map2 i 16 fun a b => ((smul 16 a b).add (.c 0x4000)).ext 15 16
  | .vpmaddwd => bin i fun _ _ a b => if isBcast i.ops then none else vec i 32 fun j => dot a b 16 32 j (smul 16)
  | .vpmaddubsw => bin i fun _ _ a b => vec i 16 fun j => satS 16 (dot a b 8 16 j usmul)
  | .vpdpwssd => bin i fun _ d a b => vec i 32 fun j => (el d 32 j).add (dot a b 16 32 j (smul 16))
  | .vpackssdw => packSs i 16
  | .vpabsw => un i fun _ a => vec i 16 fun j => .mux ((el a 16 j).ext 15 1) (zero.sub (el a 16 j)) (el a 16 j)
  | .vpminuw => minmax i 16 false false | .vpmaxuw => minmax i 16 false true
  | .vpsrlvw => shiftV i 16 .shr
  | .vprold => unI i fun _ a imm => vec i 32 fun j => rot 32 (el a 32 j) (.nat imm)
  | .vpcompressb => compress i 8 | .vpcompressw => compress i 16 | .vpcompressd => compress i 32
  | .kunpckbw => kunpack i 8 | .kunpckwd => kunpack i 16 | .kunpckdq => kunpack i 32
  | .vpmovdw => narrow i 16
  | .vaesenc => aes i false false | .vaesenclast => aes i false true | .vaesdec => aes i true false | .vaesdeclast => aes i true true
  | .vaesimc => aesimc i | .vpclmulqdq => clmul i
  | .aesenc => sse i true (aes · false false) | .aesenclast => sse i true (aes · false true)
  | .aesdec => sse i true (aes · true false) | .aesdeclast => sse i true (aes · true true)
  | .aesimc => sse i false aesimc | .pclmulqdq => sse i true clmul
  | .paddb => sse i true (map2 · 8 .add) | .paddw => sse i true (map2 · 16 .add)
  | .paddd => sse i true (map2 · 32 .add) | .paddq => sse i true (map2 · 64 .add)
  | .psubb => sse i true (map2 · 8 .sub) | .psubw => sse i true (map2 · 16 .sub)
  | .psubd => sse i true (map2 · 32 .sub) | .psubq => sse i true (map2 · 64 .sub)
  | .pmullw => sse i true (map2 · 16 (.op2 .mul))
  | .psllw => sse i true (shift · 16 .shl) | .pslld => sse i true (shift · 32 .shl) | .psllq => sse i true (shift · 64 .shl)
  | .psrlw => sse i true (shift · 16 .shr) | .psrld => sse i true (shift · 32 .shr) | .psrlq => sse i true (shift · 64 .shr)
  | .pshufd => sse i false (shuf4 · 32)
  | .pslldq => sse i true (shiftBytes · true)
  | .punpcklqdq => sse i true (unpack · 64 0) | .punpckhqdq => sse i true (unpack · 64 1)

end Isa.X86
