import Isa.Contract
/-!
# Functions under the System V calling convention

`SysV env p sig spec` is the statement proved of each public function.  The function takes up to six
pointers to byte buffers (inputs and outputs) and returns a status in `rax`.
-/
namespace Isa
open Core X86

structure Arg where
  size : Nat
  out : Bool
  deriving DecidableEq, Repr, Inhabited

structure Sig where
  entry : Nat          -- number of the first instruction
  args : List Arg
  stack : Nat          -- bytes used below the return address
  alias : Bool         -- outputs may overlap inputs
  clears : Bool := true  -- registers and stack are cleared before the return
  mx : Option W := none  -- the value of MXCSR that the function expects, if any
  kept : List Loc := []  -- further registers that keep their values
  k0 : Option W := none  -- beside mx: the value of K0 that the function expects, if any
  lost : List Loc := []  -- registers that the convention keeps and the function does not
  deriving DecidableEq, Repr, Inhabited

export X86 (rax rsp)
/-- rdi, rsi, rdx, rcx, r8, r9 -/
def argReg (i : Nat) : Loc := [7, 6, 2, 1, 8, 9].getD i 0
/-- rbx, rbp, r12 .. r15 and MXCSR -/
def calleeSaved : List Loc := [3, 5, 12, 13, 14, 15, Loc.mxcsr]
def Sig.saved (g : Sig) : List Loc := (calleeSaved ++ g.kept).filter (!g.lost.contains ·)

def _root_.Isa.Core.Mem.bytes (m : Mem) (a : W) (n : Nat) : List Byte :=
  (List.range n).map fun o => m (a + BitVec.ofNat 64 o)

/-- The address ranges `[a, a+n)` and `[b, b+k)` share no byte. -/
def Apart (a : W) (n : Nat) (b : W) (k : Nat) : Prop := a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat

def Within (x a : W) (n : Nat) : Prop := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n

/-- The lowest address of the stack that the function may use. -/
def Sig.floor (g : Sig) (reg : Loc → W) : W := reg rsp - BitVec.ofNat 64 g.stack

/-- The state at a call. -/
structure Sig.Pre (env : Env) (p : Program) (g : Sig) (s : State) : Prop where
  rip : s.rip = env.sym (.code g.entry)
  align : (s.reg rsp).toNat % 16 = 8
  mxcsr : (g.clears = true → (s.reg Loc.mxcsr).toNat < 2 ^ 16) ∧ ∀ v, g.mx = some v → s.reg Loc.mxcsr = v ∧ ∀ k, g.k0 = some k → s.reg (Loc.k 0) = k
  stackRoom : g.stack ≤ (s.reg rsp).toNat ∧ (s.reg rsp).toNat + 8 ≤ 2 ^ 64
  data : ∀ j d, p.data[j]? = some d →
    (env.sym (.data j)).toNat % d.align = 0 ∧ (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    (∀ o, o < d.size → s.mem (env.sym (.data j) + BitVec.ofNat 64 o) = byteOf d.words o) ∧
    Apart (env.sym (.data j)) d.size (g.floor s.reg) g.stack ∧
    ∀ i a, g.args[i]? = some a → a.out = true → Apart (env.sym (.data j)) d.size (s.reg (argReg i)) a.size
  args : ∀ i a, g.args[i]? = some a →
    (s.reg (argReg i)).toNat + a.size ≤ 2 ^ 64 ∧
    Apart (s.reg (argReg i)) a.size (g.floor s.reg) (g.stack + if a.out then 8 else 0) ∧
    ∀ j b, g.args[j]? = some b → i ≠ j → a.out = true → (b.out = true ∨ g.alias = false) →
      Apart (s.reg (argReg i)) a.size (s.reg (argReg j)) b.size

/-- The contents of the input buffers (`out = false`) or output buffers (`out = true`); the pointers are those of the call. -/
def Sig.bufs (g : Sig) (out : Bool) (reg : Loc → W) (m : Mem) : List (List Byte) :=
  (g.args.zipIdx.filter (·.1.out == out)).map fun a => m.bytes (reg (argReg a.2)) a.1.size

/-- The state after the return. -/
structure Sig.Post (g : Sig) (s s' : State) : Prop where
  rip : s'.rip = s.mem.word (s.reg rsp) 8 0
  rsp : s'.reg rsp = s.reg rsp + 8
  saved : ∀ l, l ∈ g.saved ∨ Loc.count ≤ l → s'.reg l = s.reg l
  mem : ∀ x, s'.mem x = s.mem x ∨ Within x (g.floor s.reg) g.stack ∨
    ∃ i a, g.args[i]? = some a ∧ a.out = true ∧ Within x (s.reg (argReg i)) a.size

/-- An access reads constant data, a buffer or the stack, and writes an output buffer or the stack only. -/
def Sig.Safe (env : Env) (p : Program) (g : Sig) (reg : Loc → W) (e : Event) : Prop :=
  let inside (a : W) (n : Nat) := a.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.toNat + n
  e.size = 0 ∨ inside (g.floor reg) g.stack ∨
  (∃ i a, g.args[i]? = some a ∧ inside (reg (argReg i)) a.size ∧ (e.isStore = true → a.out = true)) ∨
  (e.isStore = false ∧ (inside (reg rsp) 8 ∨ ∃ j d, p.data[j]? = some d ∧ inside (env.sym (.data j)) d.size))

/-- What an observer may know: the stack pointer and the pointer arguments. -/
def Sig.addrs (g : Sig) (reg : Loc → W) : List W := reg rsp :: (List.range g.args.length).map fun i => reg (argReg i)

/--
The function terminates without fault for every content of its input buffers and

* returns to its caller as the convention demands, but for the registers in `lost`, and changes only its outputs and its stack (`Post`),
* meets `spec inputs status outputs`,
* touches only its own memory (`Safe`),
* runs in constant time: the instructions executed, the addresses accessed and the operands of
  variable-time instructions (`trace`) are a function of the addresses alone,
* if `clears`, leaves nothing behind: all registers but `rax`, and the stack it used, end as functions
  (`regs`, `stack`) of the registers and the stack at the call, not of the buffers.
-/
def SysV (env : Env) (p : Program) (g : Sig)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∃ (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W)
    (stack : (Loc → W) → List Byte → List Byte),
    ∀ s u, g.Pre env p s →
      ∃ n s', run env n u s = some (s', trace (g.addrs s.reg)) ∧
        g.Post s s' ∧
        spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
        (∀ e ∈ trace (g.addrs s.reg), g.Safe env p s.reg e) ∧
        (g.clears = true →
          (∀ l, l ≠ rax → s'.reg l = regs s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)) l) ∧
          s'.mem.bytes (g.floor s.reg) g.stack = stack s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)))

/-! ## Reduction to two contracts

The function is cut at a point where all inputs have been read and no output has been written:
`c1` leads from the entry to that point, `c2` from there to the return.  With `nD` data blocks, base
`nD` is the floor of the stack and base `nD + 1 + i` is argument `i`. -/

def Sig.stackRegions (g : Sig) (nD : Nat) : List Region :=
  [⟨nD, 0, g.stack, true⟩, ⟨nD, g.stack, g.stack + 8, false⟩]

def Sig.argRegions (g : Sig) (nD : Nat) (keep : Arg → Bool) : List Region :=
  (g.args.zipIdx.filter (keep ·.1)).map fun a => ⟨nD + 1 + a.2, 0, a.1.size, a.1.out⟩

def Sig.regions1 (g : Sig) (nD : Nat) : List Region := g.stackRegions nD ++ g.argRegions nD (!·.out)
def Sig.regions2 (g : Sig) (nD : Nat) : List Region := g.stackRegions nD ++ g.argRegions nD (fun a => a.out || !g.alias)

/-- The pointers at the entry. -/
def Sig.pre1 (g : Sig) (nD : Nat) : List (Place × Val) :=
  (.reg rsp, .ptr nD (BitVec.ofNat 64 g.stack)) ::
    ((List.range g.args.length).map fun i => (.reg (argReg i), .ptr (nD + 1 + i) 0)) ++
    g.mx.toList.flatMap fun v => (.reg Loc.mxcsr, .c v) :: g.k0.toList.map fun k => (.reg (Loc.k 0), .c k)

def Val.inp? : Val → Option Nat
  | .inp i => some i
  | _ => none

/-- The place where input `i` lies. -/
def Contract.placeOf (c : Contract) (i : Nat) : Option Place :=
  (c.pre.find? (·.2 == .inp i)).map (·.1)

/-- A value known in terms of the state at the call. -/
inductive Known where
  | c (v : W)
  | ptr (base : Nat) (off : W)
  | code (i : Nat)
  | init (P : Place)      -- what lay at P at the call
  | low (P : Place) (hi : W)   -- the low 16 bits of that, below hi
  | unknown
  deriving DecidableEq, Repr, Inhabited

def Contract.known (c : Contract) (before : Place → Known) : Val → Known
  | .c v => .c v
  | .ptr b o => .ptr b o
  | .code i => .code i
  | .inp i => match c.placeOf i with
    | some P => before P
    | none => .unknown
  | .low i hi => match (c.placeOf i).map before with
    | some (.init P) | some (.low P _) => .low P hi
    | _ => .unknown
  | _ => .unknown

def Contract.after (c : Contract) (before : Place → Known) (P : Place) : Known :=
  match c.post.lookup P with
  | some v => c.known before v
  | none => before P

def Sig.atCall (g : Sig) (nD : Nat) (P : Place) : Known :=
  match (g.pre1 nD).lookup P with
  | some (.ptr b o) => .ptr b o
  | some (.c v) => .c v
  | _ => .init P

/-- The place is a register or a cell of the stack. -/
def Place.own (nD : Nat) : Place → Bool
  | .reg _ => true
  | .cell b _ => b == nD

def Known.clean (nD : Nat) : Known → Bool
  | .init P | .low P _ => P.own nD
  | .unknown => false
  | _ => true

/-- Input `i` of the second part in terms of inputs and outputs of the first. -/
def wire (g : Sig) (nD : Nat) (c1 c2 : Contract) (i : Nat) : Val :=
  match c2.placeOf i with
  | none => .any
  | some P =>
    if P.own nD || (!g.alias && c1.pre.any (·.1 == P)) then
      match c1.post.lookup P with
      | some v => v
      | none => (c1.pre.lookup P).getD .any
    else .any

def Val.Word (x y : List W) : Val → W → Prop
  | .c v, w => w = v
  | .inp i, w => w = x.getD i 0
  | .out j, w => w = y.getD j 0
  | _, _ => True

def Val.word (x y : List W) : Val → W
  | .c v => v
  | .inp i => x.getD i 0
  | .out j => y.getD j 0
  | _ => 0

def Val.pure : Val → Bool
  | .c _ | .inp _ | .out _ => true
  | _ => false

def bytesOf (ws : List W) (n : Nat) : List Byte := (List.range n).map (byteOf ws)

/-- The values named by `l` for the cells of each input or output buffer. -/
def Sig.cells (g : Sig) (nD : Nat) (out : Bool) (l : List (Place × Val)) : List (List Val × Nat) :=
  (g.args.zipIdx.filter (·.1.out == out)).map fun a =>
    ((List.range ((a.1.size + 7) / 8)).map fun k => (l.lookup (.cell (nD + 1 + a.2) k)).getD .any, a.1.size)

def cellBytes (x y : List W) (cs : List (List Val × Nat)) : List (List Byte) :=
  cs.map fun c => bytesOf (c.1.map (·.word x y)) c.2

def inpsDistinct (l : List (Place × Val)) : Bool := (l.filterMap (·.2.inp?)).Nodup

def Place.ok (g : Sig) (nD : Nat) (keep : Arg → Bool) : Place → Bool
  | .reg _ => true
  | .cell b k => if b = nD then 8 * k < g.stack + 8 else
      nD < b && match g.args[b - (nD + 1)]? with
        | some a => keep a && 8 * k < a.size
        | none => false

/-- The check of the two contracts, for calls with `rsp ≡ r (mod m)`. -/
def abiCheck (g : Sig) (nD m r : Nat) (c1 c2 : Contract) : Bool :=
  let k1 := c1.after (g.atCall nD)
  let k2 := c2.after k1
  g.args.length ≤ 6 && g.stack % 8 == 0 &&
  c1.entry == g.entry && c1.exit == .code c2.entry &&
  c1.regions == g.regions1 nD && c2.regions == g.regions2 nD &&
  c1.pub == [] && c2.pub == [] &&
  (c1.aligns ++ c2.aligns).all (fun a => a.1 == nD && m % a.2.1 == 0 && a.2.2 < a.2.1 && (a.2.2 + g.stack) % a.2.1 == r % a.2.1) &&
  inpsDistinct c1.pre && inpsDistinct c2.pre &&
  c1.pre.all (fun e => e.1.ok g nD (!·.out) && (e.2.inp?.isSome || (g.pre1 nD).contains e)) &&
  c1.post.all (fun e => e.1.ok g nD (fun _ => false)) &&
  c2.pre.all (fun e => e.1.ok g nD (fun a => a.out || !g.alias) &&
    (e.2.inp?.isSome || (e.1.own nD && (c2.known k1 e.2).clean nD && c2.known k1 e.2 == k1 e.1))) &&
  c2.post.all (fun e => e.1.ok g nD (·.out)) &&
  c2.known k1 c2.exit == .init (.cell nD (g.stack / 8)) &&
  k2 (.reg rsp) == .ptr nD (BitVec.ofNat 64 (g.stack + 8)) &&
  g.saved.all (fun l => k2 (.reg l) == g.atCall nD (.reg l) || (g.clears && l == Loc.mxcsr && k2 (.reg l) == .low (.reg l) 0)) &&
  (!g.clears || c1.post.all (fun e => !e.1.own nD || e.1 == .reg rax || (k2 e.1).clean nD) &&
    c2.post.all (fun e => !e.1.own nD || e.1 == .reg rax || (c2.known k1 e.2).clean nD)) &&
  (g.cells nD false c1.pre).all (·.1.all (·.inp?.isSome)) &&
  (g.cells nD true c2.post).all (·.1.all (·.pure)) &&
  (c1.post ++ c2.post).all fun e => match e.1 with | .reg l => l < Loc.count | _ => true

/-- How the words of the two parts are connected with each other and with the buffers. -/
structure Wiring where
  wires : List Val                 -- the first inputs of the second part, by inputs and outputs of the first
  ins : List (List Val × Nat)      -- the words and sizes of the input buffers, as inputs of the first part
  outs : List (List Val × Nat)     -- those of the output buffers, by inputs and outputs of the second
  status : Val
  deriving DecidableEq, Repr, Inhabited

def Val.data (v : Val) : Val := if v.pure then v else .any

def wiring (g : Sig) (nD : Nat) (c1 c2 : Contract) (n : Nat) : Wiring :=
  ⟨(List.range n).map fun i => (wire g nD c1 c2 i).data, g.cells nD false c1.pre, g.cells nD true c2.post,
    ((c2.post.lookup (.reg rax)).getD .any).data⟩

/-- What is left to show about words: for inputs `x1` of the first part and inputs `x2` of the second that are
wired to it, the assumptions hold and the bytes meet the specification. -/
def WordSpec (w : Wiring) (f1 f2 : List W → List W) (P1 P2 : List W → Prop)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∀ x1, P1 x1 ∧ ∀ x2, (∀ i, (w.wires.getD i .any).Word x1 (f1 x1) (x2.getD i 0)) →
    P2 x2 ∧ ∀ st, w.status.Word x2 (f2 x2) st → spec (cellBytes x1 [] w.ins) st (cellBytes x2 (f2 x2) w.outs)

end Isa
