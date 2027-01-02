import Artifacts.HinokiSelfCheck.ShiftedAvxMath

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages

def residuePtr (b : W) := b + (ShiftedImages.residue - ShiftedImages.avx2PC)

structure Post (b : W) (s t : State) : Prop where
  pc : t.rip = b+499
  index : t.reg 1 = BitVec.ofNat 64 (Wide.done (s.reg 6).toNat)
  image : avx2.In b t.mem
  written : Wide.Prefix s (Wide.done (s.reg 6).toNat) t.mem
  fixed : Wide.Fixed s t
  scalar : Ready t (s.reg 8) (s.reg 9)

def init (b : W) := [quiet (b+29),quiet (b+34),quiet (b+39),quiet (b+43),
  ⟨b+49,residuePtr b,8,false,[]⟩,quiet (b+58),quiet (b+64),quiet (b+69),quiet (b+73),
  quiet (b+77),quiet (b+81),quiet (b+85)]

def skipGroups (b : W) := [quiet (b+91),quiet (b+93)]
def prepare (b : W) := [quiet (b+220),quiet (b+225),quiet (b+228)]

def loads (b src : W) (i : Nat) : List Event :=
  [⟨b+240,Pcl.ptr src i,32,false,[]⟩,⟨b+246,Pcl.ptr src (i+2),32,false,[]⟩]

def first (b dst : W) (i : Nat) :=
  calcEvents b 251 ++ [⟨b+302,Pcl.ptr dst i,32,true,[]⟩]
def second (b dst : W) (i : Nat) :=
  calcEvents b 308 ++ [⟨b+359,Pcl.ptr dst (i+2),32,true,[]⟩]
def advance (b : W) := [quiet (b+364),quiet (b+368),quiet (b+372),quiet (b+376),
  quiet (b+379),quiet (b+382)]

def groups (b src dst : W) (i : Nat) : Nat → List Event
  | 0 => []
  | k+1 => (((loads b src i ++ first b dst i) ++ second b dst i) ++ advance b) ++
      groups b src dst (i+4) k

def test (b : W) := [quiet (b+388),quiet (b+391),quiet (b+395),quiet (b+398)]
def skip (b : W) := [quiet (b+400),quiet (b+403)]
def beginPair (b : W) := [quiet (b+405),quiet (b+408),quiet (b+412)]
def pair (b src dst : W) (i : Nat) :=
  ([⟨b+416,Pcl.ptr src i,32,false,[]⟩] : List Event) ++
    (calcEvents b 422 ++ [⟨b+473,Pcl.ptr dst i,32,true,[]⟩])
def endPair (b : W) := [quiet (b+479),quiet (b+483),quiet (b+487),quiet (b+491),
  quiet (b+494),quiet (b+497)]

def events (b src dst : W) (n : Nat) :=
  ((init b ++ (if n < 4 then skipGroups b else prepare b ++ groups b src dst 0 (n/4))) ++ test b) ++
  (if 4*(n/4)+2 ≤ n then (beginPair b ++ pair b src dst (4*(n/4))) ++ endPair b else skip b)

def cost (n : Nat) :=
  ((12 + (if n < 4 then 2 else 3 + 30*(n/4))) + 4) + (if 4*(n/4)+2 ≤ n then 21 else 2)

end Artifacts.HinokiSelfCheck.ShiftedAvx
