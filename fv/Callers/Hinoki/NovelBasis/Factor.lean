import Kernels.BinaryField.X86.PclBody

/-! Interface between the two NovelBasis arithmetic segments and the
surrounding loop. AVX and legacy SSE spill the same two values in
opposite orders. -/
namespace Callers.Hinoki.NovelBasis.Factor
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

def savedMemory (avx : Bool) (m : Mem) (sp c d : W) :=
  let p := if avx then sp + 48 else sp + 32
  let q := if avx then sp + 32 else sp + 48
  (m.write p 16 [c,d]).write q 16 [d ^^^ c,d]

def avxPre (b sp inv : W) : List Event :=
  [quiet (b+169), quiet (b+174), quiet (b+179), ⟨b+183,inv,16,false,[]⟩,
   quiet (b+189), quiet (b+195), ⟨b+201,inv+8,8,false,[]⟩, ⟨b+208,sp+48,16,true,[]⟩,
   quiet (b+214), quiet (b+218), ⟨b+222,sp+32,16,true,[]⟩, quiet (b+228),
   quiet (b+234), quiet (b+240), quiet (b+244), quiet (b+248), quiet (b+252),
   quiet (b+257), quiet (b+261), quiet (b+267), quiet (b+272), quiet (b+276),
   quiet (b+280), quiet (b+286)]

def pclPre (b sp inv invBase : W) : List Event :=
  [quiet (b+168), quiet (b+173), quiet (b+178), ⟨b+182,sp+8,8,false,[invBase]⟩,
   ⟨b+187,inv,16,false,[]⟩, quiet (b+193), quiet (b+197), quiet (b+203), quiet (b+207),
   ⟨b+213,sp+32,16,true,[]⟩, quiet (b+219), quiet (b+223), quiet (b+228),
   ⟨b+232,sp+48,16,true,[]⟩, quiet (b+238), quiet (b+244), quiet (b+248),
   quiet (b+254), quiet (b+258), quiet (b+262), quiet (b+266), quiet (b+271),
   quiet (b+275), quiet (b+281), quiet (b+286), quiet (b+290), quiet (b+294),
   quiet (b+299), quiet (b+304)]

def avxPost (b sp basis : W) : List Event :=
  [⟨b+330,basis+8,8,false,[]⟩, ⟨b+335,sp+48,16,false,[]⟩, ⟨b+341,basis,16,false,[]⟩,
   quiet (b+347), quiet (b+353), quiet (b+359), quiet (b+364),
   ⟨b+368,sp+32,16,false,[]⟩, ⟨b+376,sp+16,16,false,[]⟩,
   quiet (b+382), quiet (b+388), quiet (b+392), quiet (b+396), quiet (b+400),
   quiet (b+405), quiet (b+409), quiet (b+415), quiet (b+420), quiet (b+424),
   quiet (b+428), quiet (b+434), quiet (b+437)]

def pclPost (b sp basis : W) : List Event :=
  [⟨b+350,basis+8,8,false,[]⟩, ⟨b+355,basis,16,false,[]⟩, ⟨b+361,sp+32,16,false,[]⟩,
   quiet (b+367), quiet (b+371), quiet (b+375), quiet (b+381), quiet (b+387), quiet (b+392),
   ⟨b+396,sp+48,16,false,[]⟩, quiet (b+402), quiet (b+408), ⟨b+412,sp+16,16,false,[]⟩,
   quiet (b+418), quiet (b+424), quiet (b+428), quiet (b+432), quiet (b+436),
   quiet (b+441), quiet (b+445), quiet (b+451), quiet (b+456), quiet (b+460),
   quiet (b+464), quiet (b+469), quiet (b+474)]

structure Stack (I : Image) (b sp : W) : Prop where
  fits : b.toNat + I.bytes.length ≤ 2^64
  aligned : sp.toNat % 16 = 0
  room : sp.toNat + 64 ≤ 2^64
  sep : Apart b I.bytes.length sp 64

structure Saved (avx : Bool) (s : State) (c d : W) : Prop where
  aligned : (s.reg 4).toNat % 16 = 0
  basis : (s.reg 14 + s.reg 15).toNat % 16 = 0
  high : s.reg (if avx then 12 else 5) = d
  residue : s.mem.word (s.reg 4 + 16) 16 0 = 0x87
  lo : s.mem.word (s.reg 4 + (if avx then 48 else 32)) 16 0 = c
  hi : s.mem.word (s.reg 4 + (if avx then 48 else 32)) 16 1 = d
  mix : s.mem.word (s.reg 4 + (if avx then 32 else 48)) 16 0 = d ^^^ c

end Callers.Hinoki.NovelBasis.Factor
