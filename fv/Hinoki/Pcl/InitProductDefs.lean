import Hinoki.Pcl.ReducePrefix
import Spec.Product

/-! At the end of the vector block, the final XORs are interleaved
with scalar target-bit selection. Collect their operands here. -/
namespace Hinoki.Pcl.InitProduct
open Isa Isa.Core

def seedPtr (s : State) := s.reg 15 + s.reg 9
def dualPtr (s : State) := s.reg 2 + s.reg 9
def word (m : Mem) (p : W) := m.word p 16 1 ++ m.word p 16 0
def dot (s : State) := s.reg (.v 1 1) ++ s.reg (.v 1 0)
def limb (s : State) (i : Nat) :=
  s.reg (.v 3 i) ^^^ s.reg (.v 4 i) ^^^ s.reg (.v 7 i) ^^^ s.reg (.v 5 i)
def result (s : State) := limb s 1 ++ limb s 0

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x13b
  mem : t.mem = s.mem
  product : result t = Spec.F128.add
    (Spec.F128.mul (word s.mem (seedPtr s)) (word s.mem (seedPtr s)))
    (Spec.F128.mul (word s.mem (dualPtr s)) (dot s))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

end Hinoki.Pcl.InitProduct
