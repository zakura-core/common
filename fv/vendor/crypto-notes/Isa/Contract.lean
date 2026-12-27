import Isa.Run
import Isa.IR
/-!
# Contracts of code segments

A contract describes a piece of code from an entry instruction to an exit address: where its
inputs lie, where its outputs go, which memory it may touch, and which inputs are public.
`Valid` says that the code terminates without fault, computes a given function of the inputs,
touches only the named memory, leaves everything else as it was, and that what an observer sees
(`Event`s) is a function of the addresses and the public inputs alone.
-/
namespace Isa
open Core X86

/-- Bytes `lo .. hi-1` from the address `β base`.  Bases below the number of data blocks of the
program are those blocks; the others are arbitrary addresses (arguments, the stack frame). -/
structure Region where
  base : Nat
  lo : Nat
  hi : Nat
  w : Bool
  deriving DecidableEq, Repr, Inhabited

inductive Place where
  | reg (l : Loc)
  | cell (base k : Nat)      -- the bytes 8k .. 8k+7 from `β base` that lie in a region
  deriving DecidableEq, Repr, Inhabited

inductive Val where
  | c (v : W)
  | ptr (base : Nat) (off : W)
  | code (i : Nat)
  | inp (i : Nat)
  | out (j : Nat)
  | any
  | low (i : Nat) (hi : W)   -- the low 16 bits of input i below the constant hi (a saved MXCSR)
  deriving DecidableEq, Repr, Inhabited

structure Contract where
  entry : Nat
  regions : List Region
  aligns : List (Nat × Nat × Nat)    -- base, modulus, residue
  pre : List (Place × Val)
  post : List (Place × Val)
  exit : Val
  pub : List Nat                     -- inputs that are public
  deriving DecidableEq, Repr, Inhabited

def lowWith (w hi : W) : W := w.ext 0 16 ||| hi <<< 16

def Val.Is (env : Env) (β : Nat → W) (x y : List W) : Val → W → Prop
  | .c v, w => w = v
  | .ptr b o, w => w = β b + o
  | .code i, w => w = env.sym (.code i)
  | .inp i, w => w = x.getD i 0
  | .out j, w => w = y.getD j 0
  | .any, _ => True
  | .low i hi, w => w = lowWith (x.getD i 0) hi

def Region.Has (r : Region) (b o : Nat) : Prop := r.base = b ∧ r.lo ≤ o ∧ o < r.hi

def addr (β : Nat → W) (b o : Nat) : W := β b + BitVec.ofNat 64 o

/-- The regions of a contract together with the read-only data blocks. -/
def dataRegions : Nat → List Data → List Region
  | _, [] => []
  | j, d :: r => ⟨j, 0, d.size, false⟩ :: dataRegions (j + 1) r

def Contract.all (c : Contract) (p : Program) : List Region := dataRegions 0 p.data ++ c.regions

def CellIs (β : Nat → W) (rs : List Region) (m : Mem) (b k : Nat) (w : W) : Prop :=
  ∀ r ∈ rs, ∀ j, j < 8 → r.Has b (8 * k + j) → m (addr β b (8 * k + j)) = byteOf [w] j

def Place.Is (env : Env) (β : Nat → W) (rs : List Region) (x y : List W) (s : State) : Place × Val → Prop
  | (.reg l, v) => v.Is env β x y (s.reg l)
  | (.cell b k, v) => ∃ w, v.Is env β x y w ∧ CellIs β rs s.mem b k w

/-- Addresses: data blocks lie at their symbols, nothing wraps around, alignments hold,
and a writable region shares no byte with a region of another base. -/
structure Layout (env : Env) (p : Program) (c : Contract) (β : Nat → W) : Prop where
  data : ∀ j d, p.data[j]? = some d → β j = env.sym (.data j) ∧ (β j).toNat % d.align = 0
  nowrap : ∀ r ∈ c.all p, (β r.base).toNat + r.hi ≤ 2 ^ 64
  align : ∀ a ∈ c.aligns, (β a.1).toNat % a.2.1 = a.2.2
  sep : ∀ r ∈ c.all p, ∀ r' ∈ c.all p, r.w = true → r.base ≠ r'.base →
    (β r.base).toNat + r.hi ≤ (β r'.base).toNat + r'.lo ∨ (β r'.base).toNat + r'.hi ≤ (β r.base).toNat + r.lo

def DataIn (p : Program) (β : Nat → W) (m : Mem) : Prop :=
  ∀ j d, p.data[j]? = some d → ∀ o, o < d.size → m (addr β j o) = byteOf d.words o

structure Contract.Pre (env : Env) (p : Program) (c : Contract) (β : Nat → W) (x : List W) (s : State) : Prop where
  rip : s.rip = env.sym (.code c.entry)
  data : DataIn p β s.mem
  places : ∀ e ∈ c.pre, Place.Is env β (c.all p) x [] s e

structure Contract.Post (env : Env) (p : Program) (c : Contract) (β : Nat → W) (x y : List W) (s s' : State) : Prop where
  rip : c.exit.Is env β x y s'.rip
  places : ∀ e ∈ c.post, Place.Is env β (c.all p) x y s' e
  regs : ∀ l, (∀ v, (Place.reg l, v) ∉ c.post) → s'.reg l = s.reg l
  mem : ∀ a, s'.mem a = s.mem a ∨
    ∃ r ∈ c.regions, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr β r.base o ∧ ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post

/-- The event touches bytes of one region only, a writable one if it stores. -/
def Event.Safe (β : Nat → W) (rs : List Region) (e : Event) : Prop :=
  e.size = 0 ∨ ∃ r ∈ rs, ∃ o, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = addr β r.base o ∧ (e.isStore = true → r.w = true)

/-- The code meets the contract, computing `f`, for all inputs that satisfy `P`. -/
def Valid (env : Env) (p : Program) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  ∃ T : (Nat → W) → List W → List Event,
    ∀ β x s u, Layout env p c β → c.Pre env p β x s → P x →
      ∃ n s', run env n u s = some (s', T β (c.pub.map (x.getD · 0))) ∧
        c.Post env p β x (f x) s s' ∧
        ∀ e ∈ T β (c.pub.map (x.getD · 0)), Event.Safe β (c.all p) e

end Isa
