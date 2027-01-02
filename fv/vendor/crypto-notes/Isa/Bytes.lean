import Isa.Fetch
import Isa.Seen
/-!
# Statements on code as bytes

An image is machine code with a table of places in it, and blocks of constant data with their places.  The statements on segments and calls are those of
`Valid`, `SysV` and `A64.Aapcs`, for the machine that fetches from its memory (`runM`).  They assume that the memory holds the code and the data, and that what
the code may write lies apart from the code.  They add that such a memory exists and that only instructions of the image run.  Behind the events that depend on
public values alone there may be no-ops that depend on the address at which the run ends as well.

Barriers, landing pads (endbr64, bti) and the signing of return addresses (paciasp, autiasp) have no effect on this machine, so that the statements say nothing of them.
-/
namespace Isa
open Core

structure Image where
  a64 : Bool
  bytes : List Byte
  labels : List Nat                 -- the symbol `code k` is the byte with the number labels[k] (0 beyond the table)
  data : List (W × Data) := []      -- each block, with its distance from the first byte of the code

namespace Image
variable (I : Image)

def fetch : Mem → Env := if I.a64 then A64.fetch else X86.fetch

/-- The symbols of the image at the address base.  This environment has no code. -/
def symbols (base : W) : Env where
  code _ := none
  sym | .code k => base + BitVec.ofNat 64 (I.labels.getD k 0) | .data j => base + (I.data.getD j default).1

/-- The data, in the form that the statements on text read. -/
def program : Program := ⟨[], I.data.map (·.2), []⟩

/-- The image starts at one of the places, and does not wrap around. -/
def At (places : W → Prop) (base : W) : Prop := base.toNat + I.bytes.length ≤ 2 ^ 64 ∧ places base

/-- The memory holds the code. -/
def In (base : W) (m : Mem) : Prop := ∀ k b, I.bytes[k]? = some b → m (base + BitVec.ofNat 64 k) = b

/-- Code and data can lie in one memory. -/
def Possible (places : W → Prop) : Prop := ∃ base m, I.At places base ∧ I.In base m ∧ ∀ z ∈ I.data, (base + z.1).toNat % z.2.align = 0 ∧ (base + z.1).toNat + z.2.size ≤ 2 ^ 64 ∧
  ∀ k < z.2.size, m (base + z.1 + BitVec.ofNat 64 k) = byteOf z.2.words k

/-- The event is one of an instruction in the image. -/
def Runs (base : W) (e : Event) : Prop := (e.rip - base).toNat < I.bytes.length

/-- The events have no access and show nothing. -/
def Idle (es : List Event) : Prop := ∀ e ∈ es, e.size = 0 ∧ e.leaks = []

def Valid (places : W → Prop) (o : Observer) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  I.Possible places ∧ ∀ base, I.At places base → ∃ (T : (Nat → W) → List W → List Event) (pad : (Nat → W) → List W → W → List Event), (∀ β x r, Idle (pad β x r)) ∧
    ∀ β x s u, Layout (I.symbols base) I.program c β → c.Pre (I.symbols base) I.program β x s → P x →
      I.In base s.mem → (∀ r ∈ c.regions, r.w = true → Apart base I.bytes.length (addr β r.base r.lo) (r.hi - r.lo)) →
      ∃ n s' es, runM I.fetch o n u s = some (s', es) ∧ es = T β (c.pub.map (x.getD · 0)) ++ pad β (c.pub.map (x.getD · 0)) s'.rip ∧
        c.Post (I.symbols base) I.program β x (f x) s s' ∧
        ∀ e ∈ es, Event.Safe β (c.all I.program) e ∧ I.Runs base e

def SysV (places : W → Prop) (o : Observer) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  I.a64 = false ∧ I.Possible places ∧ ∀ base, I.At places base → ∃ (trace : List W → List Event) (pad : List W → W → List Event)
      (regs : (Loc → W) → List Byte → Loc → W) (stack : (Loc → W) → List Byte → List Byte), (∀ x r, Idle (pad x r)) ∧
    ∀ s u, g.Pre (I.symbols base) I.program s → I.In base s.mem → Apart base I.bytes.length (g.floor s.reg) g.stack →
      (∀ i a, g.args[i]? = some a → a.out = true → Apart base I.bytes.length (s.reg (argReg i)) a.size) →
      ∃ n s' es, runM X86.fetch o n u s = some (s', es) ∧ es = trace (g.addrs s.reg) ++ pad (g.addrs s.reg) s'.rip ∧
        g.Post s s' ∧
        spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
        (∀ e ∈ es, g.Safe (I.symbols base) I.program s.reg e ∧ I.Runs base e) ∧
        (g.clears = true →
          (∀ l, l ≠ rax → s'.reg l = regs s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)) l) ∧
          s'.mem.bytes (g.floor s.reg) g.stack = stack s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)))

open A64 in
def Aapcs (places : W → Prop) (o : Observer) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  I.a64 = true ∧ I.Possible places ∧ ∀ base, I.At places base → ∃ (trace : List W → List Event) (pad : List W → W → List Event)
      (regs : (Loc → W) → List Byte → Loc → W) (stack : (Loc → W) → List Byte → List Byte), (∀ x r, Idle (pad x r)) ∧
    ∀ s u, Pre (I.symbols base) I.program g s → I.In base s.mem → Apart base I.bytes.length (floor g s.reg) g.stack →
      (∀ i a, g.args[i]? = some a → a.out = true → Apart base I.bytes.length (s.reg (A64.argReg i)) a.size) →
      ∃ n s' es, runM A64.fetch o n u s = some (s', es) ∧ es = trace (addrs g s.reg) ++ pad (addrs g s.reg) s'.rip ∧
        Post g s s' ∧
        spec (bufs g false s.reg s.mem) (s'.reg ret) (bufs g true s.reg s'.mem) ∧
        (∀ e ∈ es, Safe (I.symbols base) I.program g s.reg e ∧ I.Runs base e) ∧
        (g.clears = true →
          (∀ l, l ≠ ret → s'.reg l = regs s.reg (s.mem.bytes (floor g s.reg) g.stack) l) ∧
          s'.mem.bytes (floor g s.reg) g.stack = stack s.reg (s.mem.bytes (floor g s.reg) g.stack))

end Image
end Isa
