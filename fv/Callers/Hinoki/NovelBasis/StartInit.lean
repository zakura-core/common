import Callers.Hinoki.NovelBasis.StartMeta

namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

def initMem (m : Mem) (sp : W) := m.write (sp+16) 16 [0x87,0]

def initTrace (b sp : W) : List Event :=
  [quiet (b+83),quiet (b+86),quiet (b+91),quiet (b+96),⟨b+99,sp+16,16,true,[]⟩,quiet (b+105)]

structure Init (avx : Bool) (b sp : W) (s z : State) : Prop where
  pc : z.rip = b+112
  mem : z.mem = initMem s.mem sp
  id : z.reg (index avx) = 0
  offset : z.reg 15 = 0
  residue : z.reg (.v (if avx then 5 else 4) 0) = 0x87
  kept : ∀ r : Loc, r ∈ [4,limit avx,14,3,high avx,2,Loc.mxcsr] → z.reg r = s.reg r

end Callers.Hinoki.NovelBasis.Start
