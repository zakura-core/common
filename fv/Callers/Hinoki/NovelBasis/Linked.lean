import Callers.Hinoki.NovelBasis.X86Calls
import Callers.Hinoki.NovelBasis.Factor

/-! The linked expansion loop starts after the seed store and exits
before the register pops. The tables and initial value are those of the
actual caller, and the stack pointer here is the one before CALL. -/
namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

structure Config where
  avx : Bool
  base : W
  sp : W
  p : W
  inv : W
  norm : W
  log : Nat
  ilen : Nat
  nlen : Nat
  point : Element
  initial : Mem
  mxcsr : W

namespace Config
def cap (q : Config) := 2^q.log
def index (q : Config) : Loc := if q.avx then 13 else 12
def limit (q : Config) : Loc := if q.avx then 5 else 13
def high (q : Config) : Loc := if q.avx then 12 else 5
def residue (q : Config) : Loc := Loc.v (if q.avx then 5 else 4) 0
def target (q : Config) := q.base + (if q.avx then 0xffffffffffdb3bd0 else 0x78f60)
def finish (q : Config) := q.base + (if q.avx then 455 else 496)
def ret (q : Config) := q.base + (if q.avx then 320 else 338)
def normalizer (q : Config) (i : Nat) := Single.loadElement q.initial (Pcl.ptr q.norm i)
def inverse (q : Config) (i : Nat) := Single.loadElement q.initial (Pcl.ptr q.inv i)
def current (q : Config) : Nat → Element
  | 0 => q.point
  | i+1 => let x := current q i; mul x (x ^^^ q.normalizer i)
def factor (q : Config) (i : Nat) := mul (q.current i) (q.inverse i)
def weight (q : Config) := Single.loadElement q.initial q.p
end Config

structure Safe (I : Image) (q : Config) : Prop where
  positive : 0 < q.log
  small : q.log < 63
  il : q.log ≤ q.ilen
  nl : q.log ≤ q.nlen
  ib : q.ilen < 2^64
  nb : q.nlen < 2^64
  low : 32 ≤ q.sp.toNat
  high : q.sp.toNat + 144 ≤ 2^64
  align : q.sp.toNat % 16 = 0
  array : Pcl.BufferOk q.p q.cap
  inverses : Pcl.BufferOk q.inv q.log
  normalizers : Pcl.BufferOk q.norm q.log
  stack : Apart q.p (16*q.cap) (q.sp-32) 176
  invStack : Apart q.inv (16*q.log) (q.sp-32) 96
  normStack : Apart q.norm (16*q.log) (q.sp-32) 96
  invArray : Apart q.inv (16*q.log) q.p (16*q.cap)
  normArray : Apart q.norm (16*q.log) q.p (16*q.cap)
  image : I.In q.base q.initial
  code : q.base.toNat + I.bytes.length ≤ 2^64
  codeStack : Apart q.base I.bytes.length (q.sp-32) 96
  codeArray : Apart q.base I.bytes.length q.p (16*q.cap)
  lenStack : q.initial.word (q.sp+136) 8 0 = BitVec.ofNat 64 q.cap
  outStack : q.initial.word (q.sp+128) 8 0 = q.p
  invCount : q.initial.word (q.sp+(if q.avx then 8 else 0)) 8 0 = BitVec.ofNat 64 q.ilen
  normCount : q.avx = true → q.initial.word q.sp 8 0 = BitVec.ofNat 64 q.nlen
  invPtr : q.avx = false → q.initial.word (q.sp+8) 8 0 = q.inv
  saved : q.initial.word (q.sp+16) 16 0 = 0x87

structure Registers (q : Config) (i : Nat) (s : State) : Prop where
  stack : s.reg 4 = q.sp
  limit : s.reg q.limit = BitVec.ofNat 64 q.log
  index : s.reg q.index = BitVec.ofNat 64 i
  offset : s.reg 15 = Pcl.offset i
  norm : s.reg 14 = q.norm
  table : s.reg 3 = if q.avx then q.inv else BitVec.ofNat 64 q.nlen
  mxcsr : s.reg Loc.mxcsr = q.mxcsr

structure Context (q : Config) (i : Nat) (s : State) : Prop extends Registers q i s where
  pc : s.rip = q.base+112
  point : s.reg q.high ++ s.reg 2 = q.current i
  residue : s.reg q.residue = 0x87

def Frame (q : Config) (m : Mem) :=
  ∀ a, ¬ Within a (q.sp-32) 96 → ¬ Within a q.p (16*q.cap) → m a = q.initial a

structure Post (q : Config) (s : State) : Prop where
  pc : s.rip = q.finish
  stack : s.reg 4 = q.sp
  frame : Frame q s.mem
  mxcsr : s.reg Loc.mxcsr = q.mxcsr
  result : ∀ j, j < q.cap →
    Single.loadElement s.mem (Pcl.ptr q.p j) = value q.weight q.factor q.log j

end Callers.Hinoki.NovelBasis.Linked
