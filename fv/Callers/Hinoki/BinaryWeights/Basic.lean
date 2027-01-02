import Kernels.BinaryField.X86.PclLoop

/-! Forward projection closure. The stack pointer is the value just before
CALL. The fields mask, shift and dst are pointers into the captured state. -/
namespace Callers.Hinoki.BinaryWeights
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

structure Config where
  avx : Bool
  base : W
  sp : W
  rows : W
  cols : W
  slots : W
  vec : W
  dst : W
  mask : W
  shift : W
  log : Nat
  ncols : Nat
  cap : Nat

namespace Config
def nrows (q : Config) := 2^q.log
def row (q : Config) (bit : Nat) := bit % q.nrows
def col (q : Config) (bit : Nat) := bit / q.nrows
def count (q : Config) (bit len : Nat) := min (q.nrows - q.row bit) len
def src (q : Config) (bit : Nat) := Pcl.ptr q.rows (q.row bit)
def out (q : Config) (dst : Nat) := Pcl.ptr q.slots dst
def column (q : Config) (bit : Nat) := Pcl.ptr q.cols (q.col bit)
def target (q : Config) := q.base + (if q.avx then 0x11520 else 0xfffffffffff50840)
def ret (q : Config) := q.base + 223
def push (q : Config) (m : Mem) := m.write (q.sp-8) 8 [q.ret]
def product (q : Config) (m : Mem) (bit : Nat) :=
  mul (Single.loadElement m (q.src bit)) (Single.loadElement m (q.column bit))
end Config

structure Head (q : Config) (bit len : Nat) (s : State) : Prop where
  pc : s.rip = q.base + 96
  stack : s.reg 4 = q.sp
  bitReg : s.reg 14 = BitVec.ofNat 64 bit
  length : s.reg 3 = BitVec.ofNat 64 len
  rows : s.reg 12 = BitVec.ofNat 64 q.nrows
  vec : s.reg 5 = q.vec
  dst : s.reg 15 = q.dst

structure Header (q : Config) (m : Mem) : Prop where
  mask : m.word (q.sp+32) 8 0 = q.mask
  rows : m.word (q.sp+16) 8 0 = q.rows
  cols : m.word (q.sp+8) 8 0 = q.cols
  shift : m.word (q.sp+24) 8 0 = q.shift
  ncols : m.word q.sp 8 0 = BitVec.ofNat 64 q.ncols

structure Inputs (q : Config) (m : Mem) : Prop where
  mask : m.word q.mask 8 0 = BitVec.ofNat 64 (q.nrows-1)
  shift : m.word q.shift 1 0 = BitVec.ofNat 64 q.log
  slots : m.word (q.vec+8) 8 0 = q.slots
  cap : m.word (q.vec+16) 8 0 = BitVec.ofNat 64 q.cap

structure ReadOnly (q : Config) (p : W) (n : Nat) : Prop where
  fits : p.toNat + n ≤ 2^64
  stack : Apart p n (q.sp-32) 32
  array : Apart p n q.slots (16*q.cap)
  dst : Apart p n q.dst 8

structure Fixed (q : Config) : Prop where
  low : 32 ≤ q.sp.toNat
  high : q.sp.toNat + 96 ≤ 2^64
  small : q.log < 64
  rows : Pcl.BufferOk q.rows q.nrows
  cols : Pcl.BufferOk q.cols q.ncols
  slots : Pcl.BufferOk q.slots q.cap
  rowsRO : ReadOnly q q.rows (16*q.nrows)
  colsRO : ReadOnly q q.cols (16*q.ncols)
  maskRO : ReadOnly q q.mask 8
  shiftRO : ReadOnly q q.shift 1
  vecRO : ReadOnly q q.vec 24
  headerRO : ReadOnly q q.sp 40
  dstFit : q.dst.toNat + 8 ≤ 2^64
  dstStack : Apart q.dst 8 (q.sp-32) 32
  dstArray : Apart q.dst 8 q.slots (16*q.cap)
  slotsStack : Apart q.slots (16*q.cap) (q.sp-32) 32

structure Bounds (q : Config) (bit len dst : Nat) : Prop where
  positive : 0 < len
  fits : bit + len < 2^64
  cols : bit + len ≤ q.nrows * q.ncols
  slots : dst + len ≤ q.cap

def Stable (q : Config) (m m' : Mem) :=
  ∀ a, ¬ Within a (q.sp-32) 32 → ¬ Within a q.slots (16*q.cap) →
    ¬ Within a q.dst 8 → m' a = m a

def Frame (q : Config) (dst len : Nat) (m m' : Mem) :=
  ∀ a, ¬ Within a (q.sp-32) 32 → ¬ Within a (q.out dst) (16*len) →
    ¬ Within a q.dst 8 → m' a = m a

/-- Offset from the forwarding closure entry to the linked scalar operation. -/
def targetOffset (avx : Bool) : W := if avx then 0x11520 else 0xfffffffffff50840

structure Invoke (q : Config) (bit len dst : Nat) (s t : State) (off : W := targetOffset q.avx) : Prop where
  pc : t.rip = q.base + off
  stack : t.reg 4 = q.sp-8
  src : t.reg 7 = q.src bit
  dstReg : t.reg 2 = q.out dst
  length : t.reg 6 = BitVec.ofNat 64 (q.count bit len)
  equal : t.reg 1 = t.reg 6
  factor : t.reg 9 ++ t.reg 8 = Single.loadElement s.mem (q.column bit)
  mem : t.mem = q.push s.mem
  count : t.reg 13 = BitVec.ofNat 64 (q.count bit len)
  kept : ∀ r ∈ [3,5,12,14,15,Loc.mxcsr], t.reg r = s.reg r

structure Returned (q : Config) (bit len dst : Nat) (s z : State) : Prop where
  pc : z.rip = q.ret
  stack : z.reg 4 = q.sp
  count : z.reg 13 = BitVec.ofNat 64 (q.count bit len)
  kept : ∀ r ∈ [3,5,12,14,15,Loc.mxcsr], z.reg r = s.reg r
  result : ∀ j, j < q.count bit len →
    Single.loadElement z.mem (Pcl.ptr (q.out dst) j) =
      mul (Single.loadElement s.mem (Pcl.ptr (q.src bit) j)) (Single.loadElement s.mem (q.column bit))
  frame : ∀ a, ¬ Within a (q.sp-32) 32 → ¬ Within a (q.out dst) (16*q.count bit len) →
    z.mem a = s.mem a

structure LoopPost (q : Config) (bit len dst : Nat) (s t : State) : Prop where
  pc : t.rip = q.base+238
  stack : t.reg 4 = q.sp
  mx : t.reg Loc.mxcsr = s.reg Loc.mxcsr
  dstNow : t.mem.word q.dst 8 0 = BitVec.ofNat 64 (dst+len)
  result : ∀ j, j < len → Single.loadElement t.mem (q.out (dst+j)) = q.product s.mem (bit+j)
  frame : Frame q dst len s.mem t.mem

end Callers.Hinoki.BinaryWeights
