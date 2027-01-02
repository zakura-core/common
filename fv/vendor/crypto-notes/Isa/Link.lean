import Isa.Bytes
/-!
# From the text of a program to its bytes: the check

`rows` compares each instruction of a parsed text with what the decoder reads at its place in an image.  Addresses of code are compared as distances
from the first byte.  Those of data are not compared but returned as `Owed`, so that they can be left to the linker.  LinkSound.lean proves what the check gives.
-/
namespace Isa.Link
open Core

/-- Equality, in a definition that the copies for the kernel (`kernelize`) leave as it is. -/
@[irreducible] def is {α : Type} [DecidableEq α] (a b : α) : Bool := decide (a = b)

/-- The instruction at the start of the bytes, and its length. -/
def decode (a64 : Bool) (bs : List Byte) : Option (Instr × Nat) :=
  if a64 then
    match bs with
    | a :: b :: c :: d :: _ => (A64.decode (d ++ c ++ b ++ a)).map (·, 4)
    | _ => none
  else X86.decode bs

/-- The address at the distance c from the first byte, in expressions in which `next` stands for the address of that byte. -/
def rel (c : W) : E := .op .add .next (.src (.c c)) (.src (.c 0))

def plus (a b c : E) : E :=
  match a, b with
  | .op .add .next (.src (.c x)) _, .src (.c y) => rel (x + y)
  | _, _ => .op .add a b c

/-- Symbols lie at the distances off, the following instruction at the distance n. -/
def norm (off : Sym → Option W) (n : W) : E → Option E
  | .sym s => (off s).map rel
  | .next => some (rel n)
  | .op o a b c => do
    let (a, b, c) := (← norm off n a, ← norm off n b, ← norm off n c)
    some (match o with | .add => plus a b c | _ => .op o a b c)
  | .sel x l => (norm off n x).map (.sel · l)
  | e => some e

def normAll (off : Sym → Option W) (n : W) (l : List E) : Option (List E) := l.mapM (norm off n)

/-- The pairs of distances that have to agree for two expressions to be the same. -/
def same : E → E → Option (List (W × W))
  | .op o a b c, .op o' a' b' c' =>
    if is o o' then
      match a, b, a', b' with
      | .next, .src (.c x), .next, .src (.c y) => (same c c').map ((x, y) :: ·)
      | _, _, _, _ => do some ((← same a a') ++ (← same b b') ++ (← same c c'))
    else none
  | .sel x l, .sel x' l' => if is l l' then same x x' else none
  | a, b => if is a b then some [] else none

def sameAll : List E → List E → Option (List (W × W))
  | [], [] => some []
  | a :: r, b :: q => do some ((← same a b) ++ (← sameAll r q))
  | _, _ => none

/-- The expressions of a micro-operation but for the target of a jump; that target; the micro-operation with other expressions. -/
def exprs (μ : Micro) : List E :=
  μ.acc.toList.flatMap (fun x => x.addr :: x.store) ++ μ.sets.map (·.2) ++ μ.leaks ++ μ.require ++
    match μ.next with | .branch c _ => [c] | _ => []

def target (μ : Micro) : E := match μ.next with | .fall => .src (.c 0) | .jump t | .branch _ t => t

def mapE (f : E → E) (μ : Micro) : Micro where
  acc := μ.acc.map fun x => { x with addr := f x.addr, store := x.store.map f }
  sets := μ.sets.map fun p => (p.1, f p.2)
  undef := μ.undef
  leaks := μ.leaks.map f
  require := μ.require.map f
  next := match μ.next with | .fall => .fall | .jump t => .jump (f t) | .branch c t => .branch (f c) (f t)

def noSym : E → Bool
  | .sym _ => false
  | .op _ a b c => noSym a && noSym b && noSym c
  | .sel x _ => noSym x
  | _ => true

/-- Without the marks that are not in the bytes, and without the choice between VEX and EVEX. -/
def strip (x : Instr) : Instr := { mn := x.mn, ops := x.ops, mask := x.mask, zero := x.zero }

def isNop (y : Instr) : Bool := is y { mn := .s .nop } || is y { mn := .a .nop }

/-- On AArch64 nop or bti c: the signing of return addresses is no padding. -/
def calm (a64 : Bool) (ws : List Byte) : Bool := !a64 || is (ws.take 4) [0x1f, 0x20, 0x03, 0xd5] || is (ws.take 4) [0x5f, 0x24, 0x03, 0xd5]

/-- The next `left` bytes are no-ops, after `skip` bytes that belong to the instruction before. -/
def pads (a64 : Bool) : (left skip : Nat) → List Byte → Bool
  | 0, skip, _ => skip == 0
  | left + 1, skip + 1, ws => pads a64 left skip ws.tail
  | left + 1, 0, ws =>
    match decode a64 ws with
    | some (y, n + 1) => isNop y && calm a64 ws && pads a64 left n ws.tail
    | _ => false

/-- What is left to show: two distances agree; or adrp and add at the byte a, or nop and adr as some linkers make of them, put the address at the distance t into the register d. -/
inductive Owed where
  | eq (x y : W)
  | pair (a d : Nat) (t : W)

def adrp (d : Nat) (δ : W) : Instr := { mn := .a (.adrp d), ops := [.mem { disp := δ, rel := true }] }
def adr (d : Nat) (s : Sym) (disp : W) : Instr := { mn := .a (.adr d), ops := [.mem { sym := some s, disp }] }
def near (d : Nat) (δ : W) : Instr := { mn := .a (.adr d), ops := [.mem { disp := δ, rel := true }] }
def addImm (d : Nat) (v : W) : Instr := { mn := .a (.addsub false false true d d (.imm v)) }

def Owed.Holds (I : Image) (base : W) : Owed → Prop
  | .eq x y => x = y
  | .pair a d t => (∃ δ v, decode true (I.bytes.drop a) = some (adrp d δ, 4) ∧ decode true (I.bytes.drop (a + 4)) = some (addImm d v, 4) ∧
      base + t = ((base + BitVec.ofNat 64 (a + 4) + δ) &&& ~~~0xfff) + v) ∨
    ∃ δ, decode true (I.bytes.drop a) = some ({ mn := .a .nop }, 4) ∧ calm true (I.bytes.drop a) = true ∧ decode true (I.bytes.drop (a + 4)) = some (near d δ, 4) ∧
      base + t = base + BitVec.ofNat 64 (a + 4 + 4) + δ

/-- For an image that is linked (on AArch64, at a multiple of 4096). -/
def Owed.ok (I : Image) : Owed → Bool
  | .eq x y => x == y
  | .pair a d t => I.a64 &&
    match decode true (I.bytes.drop a), decode true (I.bytes.drop (a + 4)) with
    | some (x, 4), some (y, 4) =>
      match x.ops, y.mn with
      | [.mem m], .a (.addsub _ _ _ _ _ (.imm v)) => is x (adrp d m.disp) && is y (addImm d v) && t == ((BitVec.ofNat 64 (a + 4) + m.disp) &&& ~~~0xfff) + v
      | _, _ => false
    | _, _ => false

def off (I : Image) : Sym → W
  | .code k => BitVec.ofNat 64 (I.labels.getD k 0)
  | .data j => (I.data.getD j default).1

/-- The instruction names a symbol with the property p. -/
def names (x : Instr) (p : Sym → Bool) : Bool := x.ops.any fun | .label s => p s | .mem m => m.sym.any p | _ => false

/-- Barriers and no-ops have the same micro-operation; their mnemonics are compared. -/
def idle (μ : Micro) : Bool := is μ {}

/-- The target t' in the bytes is the target t in the text, or no-ops lead from it to t.  The following instruction of the text is at b.
A branch to it is refused where the two ways differ in their no-ops; `sure` says that falling through has none, or cannot happen. -/
def aim (I : Image) (b : Nat) (sure : Bool) (t t' : E) : Bool :=
  match t, t' with
  | .op .add .next (.src (.c c)) _, .op .add .next (.src (.c c')) _ =>
    (c == c' && sure) || c.toNat != b && (c == c' || c'.toNat < c.toNat && (!I.a64 || c'.toNat % 4 == 0) && pads I.a64 (c.toNat - c'.toNat) 0 (I.bytes.drop c'.toNat))
  | _, _ => is t t' && sure

/-- The instruction x at the bytes from a to b, of which ws are those from a on. -/
def one (I : Image) (o : Observer) (x : Instr) (a b : Nat) (ws : List Byte) : Option (List Owed) :=
  match decode I.a64 ws with
  | none => none
  | some (y, n) =>
    if !names x (fun _ => true) && a + n == b && is y (strip x) then
      if (sem (x.seenBy o)).all fun μ => (target μ :: exprs μ).all noSym then some [] else none
    else do
      let μ ← sem (x.seenBy o)
      let ν ← sem (y.seenBy o)
      let l ← sameAll (← normAll (fun s => some (off I s)) (.ofNat 64 b) (exprs μ)) (← normAll (fun _ => none) (.ofNat 64 (a + n)) (exprs ν))
      if is (mapE (fun _ => .next) μ) (mapE (fun _ => .next) ν) && (!idle μ || is x.mn y.mn) && a + n ≤ b &&
          ((μ.next matches .jump _) || pads I.a64 (b - a) n ws) && aim I b (a + n == b || !(μ.next matches .branch ..))
            (← norm (fun s => some (off I s)) (.ofNat 64 b) (target μ)) (← norm (fun _ => none) (.ofNat 64 (a + n)) (target ν)) then
        if names x (· matches .data _) then some (l.map fun z => .eq z.1 z.2) else if l.all fun z => z.1 == z.2 then some [] else none
      else none

/-- A trap has no step, and its bytes are not read; neither are those behind a jump.  The address of a symbol is one instruction of the text and two in the bytes. -/
def row (I : Image) (o : Observer) (x : Instr) (a b : Nat) (ws : List Byte) : Option (List Owed) :=
  if a < b && b < 2 ^ 64 && (!I.a64 || a % 4 == 0) && !(x.forPublic && x.plainLoad && o.contains .reload) then
    match x.mn, x.ops with
    | .s .ud, _ | .a .udf, _ => some []
    | .a (.adr d), [.mem { sym := some s, disp, .. }] =>
      if I.a64 && a + 8 ≤ b then (if d < 31 && is (strip x) (adr d s disp) && pads true (b - a) 8 ws then some [.pair a d (off I s + disp)] else none) else one I o x a b ws
    | _, _ => one I o x a b ws
  else none

def rows (I : Image) (o : Observer) : List Instr → List Nat → List Byte → Option (List Owed)
  | [], _, _ => some []
  | x :: xs, a :: b :: ps, ws => (row I o x a b ws).bind fun l => (rows I o xs (b :: ps) (ws.drop (b - a))).map (l ++ ·)
  | _, _, _ => none

/-- The check of m instructions from number i on. -/
def part (p : Program) (I : Image) (o : Observer) (i m : Nat) : Option (List Owed) :=
  rows I o ((p.code.drop i).take m) (I.labels.drop i) (I.bytes.drop (I.labels.getD i 0))

/-- The same for an image without holes. -/
def partOk (p : Program) (I : Image) (o : Observer) (i m : Nat) : Bool := (part p I o i m).any (·.all (·.ok I))

/-- Code and data fit into one memory at the address 2^62: the blocks are aligned and apart, and each lies apart from the code or in it, with the same bytes. -/
def fits (I : Image) (align : Nat) : Bool :=
  let n := I.bytes.length
  let at' := fun (z : W × Data) => (2 ^ 62 + z.1.toNat) % 2 ^ 64
  2 ^ 62 % align == 0 && n ≤ 2 ^ 62 && decide (I.data.Pairwise fun y z => at' y + y.2.size ≤ at' z ∨ at' z + z.2.size ≤ at' y) &&
  I.data.all fun z => at' z % z.2.align == 0 && at' z + z.2.size ≤ 2 ^ 64 &&
    (at' z + z.2.size ≤ 2 ^ 62 || 2 ^ 62 + n ≤ at' z || z.1.toNat + z.2.size ≤ n && (I.bytes.drop z.1.toNat).take z.2.size == (List.range z.2.size).map (byteOf z.2.words))

end Isa.Link
