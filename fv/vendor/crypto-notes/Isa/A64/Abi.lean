import Isa.Abi
import Isa.A64.Sem
/-!
# Functions under the AArch64 procedure call standard

`Aapcs env p sig spec` is the statement proved of each public AArch64 function, as `SysV` is of each x86-64 one.  The
function takes up to eight pointers to byte buffers in x0 .. x7 and returns a status in x0; it returns to the address
that x30 held at the call, with sp as it was; x18 (the platform register), x19 .. x29, the low 64 bits of v8 .. v15
(d8 .. d15), FPCR and PSTATE.DIT keep their values.  The signature is x86's `Sig`: `stack` counts the bytes below sp
that the function uses (AArch64 has no red zone and no return address on the stack), and `mx` is the value of FPCR
that a function expects, if any; `k0` and `lost` play no part.
-/
namespace Isa.A64
open Isa Core X86

/-- x0 .. x7. -/
def argReg (i : Nat) : Loc := xLoc i
def ret : Loc := xLoc 0
def link : Loc := xLoc 30

/-- x18 .. x29, d8 .. d15 (the low lanes of v8 .. v15), FPCR and PSTATE.DIT. -/
def calleeSaved : List Loc :=
  (List.range 12).map (fun i => xLoc (18 + i)) ++ (List.range 8).map (fun i => Loc.v (8 + i) 0) ++ [fpcrLoc, ditLoc]

/-- The lowest address of the stack that the function may use. -/
def floor (g : Sig) (reg : Loc → W) : W := reg spLoc - BitVec.ofNat 64 g.stack

/-- The state at a call. -/
structure Pre (env : Env) (p : Program) (g : Sig) (s : State) : Prop where
  rip : s.rip = env.sym (.code g.entry)
  align : (s.reg spLoc).toNat % 16 = 0
  fpcr : ∀ v, g.mx = some v → s.reg fpcrLoc = v
  stackRoom : g.stack ≤ (s.reg spLoc).toNat
  data : ∀ j d, p.data[j]? = some d →
    (env.sym (.data j)).toNat % d.align = 0 ∧ (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    (∀ o, o < d.size → s.mem (env.sym (.data j) + BitVec.ofNat 64 o) = byteOf d.words o) ∧
    Apart (env.sym (.data j)) d.size (floor g s.reg) g.stack ∧
    ∀ i a, g.args[i]? = some a → a.out = true → Apart (env.sym (.data j)) d.size (s.reg (argReg i)) a.size
  args : ∀ i a, g.args[i]? = some a →
    (s.reg (argReg i)).toNat + a.size ≤ 2 ^ 64 ∧
    Apart (s.reg (argReg i)) a.size (floor g s.reg) g.stack ∧
    ∀ j b, g.args[j]? = some b → i ≠ j → a.out = true → (b.out = true ∨ g.alias = false) →
      Apart (s.reg (argReg i)) a.size (s.reg (argReg j)) b.size

/-- The contents of the input buffers (`out = false`) or output buffers (`out = true`); the pointers are those of the call. -/
def bufs (g : Sig) (out : Bool) (reg : Loc → W) (m : Mem) : List (List Byte) :=
  (g.args.zipIdx.filter (·.1.out == out)).map fun a => m.bytes (reg (argReg a.2)) a.1.size

/-- The state after the return. -/
structure Post (g : Sig) (s s' : State) : Prop where
  rip : s'.rip = s.reg link
  sp : s'.reg spLoc = s.reg spLoc
  saved : ∀ l, l ∈ calleeSaved ++ g.kept ∨ Loc.count ≤ l → s'.reg l = s.reg l
  mem : ∀ x, s'.mem x = s.mem x ∨ Within x (floor g s.reg) g.stack ∨
    ∃ i a, g.args[i]? = some a ∧ a.out = true ∧ Within x (s.reg (argReg i)) a.size

/-- An access reads constant data, a buffer or the stack, and writes an output buffer or the stack only. -/
def Safe (env : Env) (p : Program) (g : Sig) (reg : Loc → W) (e : Event) : Prop :=
  let inside (a : W) (n : Nat) := a.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.toNat + n
  e.size = 0 ∨ inside (floor g reg) g.stack ∨
  (∃ i a, g.args[i]? = some a ∧ inside (reg (argReg i)) a.size ∧ (e.isStore = true → a.out = true)) ∨
  (e.isStore = false ∧ ∃ j d, p.data[j]? = some d ∧ inside (env.sym (.data j)) d.size)

/-- What an observer may know: the stack pointer and the pointer arguments. -/
def addrs (g : Sig) (reg : Loc → W) : List W := reg spLoc :: (List.range g.args.length).map fun i => reg (argReg i)

/--
The function terminates without fault for every content of its input buffers and

* returns to its caller as the standard demands and changes only its outputs and its stack (`Post`),
* meets `spec inputs status outputs`,
* touches only its own memory (`Safe`),
* runs in constant time: the instructions executed, the addresses accessed and the operands of
  variable-time instructions (`trace`) are a function of the addresses alone,
* if `clears`, leaves nothing behind: all registers but x0, and the stack it used, end as functions
  (`regs`, `stack`) of the registers and the stack at the call, not of the buffers.
-/
def Aapcs (env : Env) (p : Program) (g : Sig)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∃ (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W)
    (stack : (Loc → W) → List Byte → List Byte),
    ∀ s u, Pre env p g s →
      ∃ n s', run env n u s = some (s', trace (addrs g s.reg)) ∧
        Post g s s' ∧
        spec (bufs g false s.reg s.mem) (s'.reg ret) (bufs g true s.reg s'.mem) ∧
        (∀ e ∈ trace (addrs g s.reg), Safe env p g s.reg e) ∧
        (g.clears = true →
          (∀ l, l ≠ ret → s'.reg l = regs s.reg (s.mem.bytes (floor g s.reg) g.stack) l) ∧
          s'.mem.bytes (floor g s.reg) g.stack = stack s.reg (s.mem.bytes (floor g s.reg) g.stack))

/-- The function at the symbol `name` meets the specification under the procedure call standard. -/
def Exported (env : Env) (p : Program) (name : String) (g : Sig)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  p.labels.lookup name = some g.entry ∧ Aapcs env p g spec

end Isa.A64
