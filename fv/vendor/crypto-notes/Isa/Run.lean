import Isa.Sem
/-!
# The machine: states, steps, observable events
-/
namespace Isa.Core

abbrev Byte := BitVec 8
abbrev Mem := W → Byte

structure State where
  reg : Loc → W
  mem : Mem
  rip : W

/-- The loaded code (instruction at an address and the address of the following one) and the symbols. -/
structure Env where
  code : W → Option (Instr × W)
  sym : Sym → W

/-- Little-endian value of `n` bytes at `a`. -/
def Mem.readNat (m : Mem) (a : W) : Nat → Nat
  | 0 => 0
  | n + 1 => (m a).toNat + 256 * Mem.readNat m (a + 1) n

/-- Word `i` of the `size` bytes at `a`, zero extended. -/
def Mem.word (m : Mem) (a : W) (size i : Nat) : W :=
  BitVec.ofNat 64 (m.readNat (a + BitVec.ofNat 64 (8 * i)) (min 8 (size - 8 * i)))

/-- Byte `j` of a list of little-endian words. -/
def byteOf (ws : List W) (j : Nat) : Byte :=
  BitVec.ofNat 8 ((ws.getD (j / 8) 0).toNat >>> (8 * (j % 8)))

def Mem.write (m : Mem) (a : W) (size : Nat) (ws : List W) : Mem :=
  fun x => if (x - a).toNat < size then byteOf ws (x - a).toNat else m x

def Src.eval (reg : Loc → W) (ld : Nat → W) : Src → W
  | .loc l => reg l
  | .m i => ld i
  | .c v => v

def E.eval (sym : Sym → W) (nx : W) (reg : Loc → W) (ld : Nat → W) : E → W
  | .src s => s.eval reg ld
  | .sym s => sym s
  | .next => nx
  | .op o a b c => o.eval (a.eval sym nx reg ld) (b.eval sym nx reg ld) (c.eval sym nx reg ld)
  | .sel x alts => (alts.getD (x.eval sym nx reg ld).toNat (.c 0)).eval reg ld

/-- What an observer of timing and caches sees of one step (the leakage model). -/
structure Event where
  rip : W
  addr : W
  size : Nat       -- 0: no bytes are touched
  isStore : Bool
  leaks : List W
  deriving DecidableEq

def setAll (reg : Loc → W) : List (Loc × W) → Loc → W
  | [] => reg
  | (l, v) :: r => setAll (fun x => if x = l then v else reg x) r

/-- One micro-instruction; `u` supplies the unspecified values; `none` is a fault. -/
def Micro.step (μ : Micro) (sym : Sym → W) (nx : W) (u : Loc → W) (s : State) : Option (State × Event) :=
  let a : W := match μ.acc with
    | some x => x.addr.eval sym nx s.reg (fun _ => 0)
    | none => 0
  let ld : Nat → W := match μ.acc with
    | some x => if x.load then s.mem.word a x.size else fun _ => 0
    | none => fun _ => 0
  let ev := E.eval sym nx s.reg ld
  let mem := match μ.acc with
    | some x => if x.store.isEmpty then s.mem else s.mem.write a x.size (x.store.map ev)
    | none => s.mem
  let reg := setAll s.reg (μ.sets.map (fun p => (p.1, ev p.2)) ++ μ.undef.map (fun l => (l, u l)))
  let rip := match μ.next with
    | .fall => nx
    | .jump t => ev t
    | .branch c t => if ev c = 0 then nx else ev t
  let e : Event := match μ.acc with
    | some x => ⟨s.rip, a, x.size, !x.store.isEmpty, μ.leaks.map ev⟩
    | none => ⟨s.rip, 0, 0, false, μ.leaks.map ev⟩
  if (match μ.acc with | some x => a.toNat % x.align == 0 | none => true) && (μ.require.map ev).all (· != 0) then some (⟨reg, mem, rip⟩, e) else none

def step (env : Env) (u : Loc → W) (s : State) : Option (State × Event) :=
  match env.code s.rip with
  | none => none
  | some (i, nx) =>
    match sem i with
    | none => none
    | some μ => μ.step env.sym nx u s

/-- `n` steps; `u t` supplies the unspecified values of step `t`. -/
def run (env : Env) : Nat → (Nat → Loc → W) → State → Option (State × List Event)
  | 0, _, s => some (s, [])
  | n + 1, u, s =>
    match step env (u 0) s with
    | none => none
    | some (s', e) =>
      match run env n (fun t => u (t + 1)) s' with
      | none => none
      | some (s'', es) => some (s'', e :: es)

/-- The same code, watched by the observer o. -/
def Env.seenBy (o : Observer) (env : Env) : Env := { env with code := fun a => (env.code a).map fun x => (x.1.seenBy o, x.2) }

/-- The code of the program lies in the environment: instruction `i` at symbol `code i`. -/
def Loaded (env : Env) (p : Program) : Prop :=
  ∀ i ins, p.code[i]? = some ins → env.code (env.sym (.code i)) = some (ins, env.sym (.code (i + 1)))

end Isa.Core
