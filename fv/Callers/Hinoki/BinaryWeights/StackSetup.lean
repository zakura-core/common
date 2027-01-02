import Callers.Hinoki.BinaryWeights.StackFields

namespace Callers.Hinoki.BinaryWeights.Stack
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis

def setupEvents (q : Config) (obj : W) : List Event :=
  let b := q.base
  [quiet (b+23),quiet (b+26),⟨b+29,obj+0,8,false,[q.mask]⟩,⟨b+32,q.sp+32,8,true,[]⟩,
    ⟨b+37,obj+8,8,false,[q.rows]⟩,⟨b+41,q.sp+16,8,true,[]⟩,
    ⟨b+46,obj+16,8,false,[BitVec.ofNat 64 q.nrows]⟩,⟨b+50,obj+40,8,false,[q.shift]⟩,
    ⟨b+54,q.sp+24,8,true,[]⟩,⟨b+59,obj+32,8,false,[BitVec.ofNat 64 q.ncols]⟩,
    ⟨b+63,q.sp+0,8,true,[]⟩,⟨b+67,obj+24,8,false,[q.cols]⟩,⟨b+71,q.sp+8,8,true,[]⟩,
    ⟨b+76,obj+48,8,false,[q.vec]⟩,⟨b+80,obj+56,8,false,[q.dst]⟩,quiet (b+84)]

structure Prepared (I : Image) (q : Config) (bit len : Nat) (s t : State) : Prop where
  head : Head q bit len t
  image : I.In q.base t.mem
  header : Header q t.mem
  mx : t.reg Loc.mxcsr = s.reg Loc.mxcsr
  frame : Locals q.sp s.mem t.mem
  keep : ∀ a, Within a (q.sp+40) 56 → t.mem a = saves s q.sp a

theorem setup {q : Config} {s t : State} {I : Image} {bit len : Nat}
    (d : Layout I) (r : Room I q.base q.sp) (hm : I.In q.base s.mem)
    (start : Begun I q.base q.sp s t) (nz : s.reg 2 ≠ 0)
    (x : s.reg 6 = BitVec.ofNat 64 bit) (n : s.reg 2 = BitVec.ofNat 64 len)
    (f : Fields q (s.reg 7) s.mem) (fit : (s.reg 7).toNat+64 ≤ 2^64)
    (sep : Apart (s.reg 7) 64 q.sp 88) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi t u (setupEvents q (s.reg 7)) (Prepared I q bit len s) := by
  have ptr (v : W) : t.reg 7 + v = s.reg 7 + v := by rw [start.keep 7 (by decide)]
  have sp (v : W) : t.reg 4 + v = q.sp + v := by rw [start.stack]
  have pc := start.pc
  rw [ite_eq_right nz] at pc
  have a : Locals q.sp s.mem t.mem := by rw [start.mem]; exact localsSaved r s
  have b := a.store r (d := 32) (by decide) q.mask
  have c := b.store r (d := 16) (by decide) q.rows
  have e := c.store r (d := 24) (by decide) q.shift
  have g := e.store r (d := 0) (by decide) (BitVec.ofNat 64 q.ncols)
  have h := g.store r (d := 8) (by decide) q.cols
  have reads {m : Mem} (k : Locals q.sp s.mem m) := fields f k fit sep
  unfold setupEvents
  refine Start.copy (b := q.base) d.x d.len start.image pc ?_
  refine Start.copy (b := q.base) d.x d.bit start.image rfl ?_
  refine Start.read (b := q.base) d.x d.mask ?_ rfl ?_ ?_ ?_
  · exact start.image
  · exact ptr 0
  · exact (reads a).mask
  refine Start.send (b := q.base) d.x d.putMask ?_ rfl ?_ rfl ?_
  · exact start.image
  · exact sp 32
  refine Start.read (b := q.base) d.x d.rows ?_ rfl ?_ ?_ ?_
  · exact (b.image r hm)
  · exact ptr 8
  · exact (reads b).rows
  refine Start.send (b := q.base) d.x d.putRows ?_ rfl ?_ rfl ?_
  · exact (b.image r hm)
  · exact sp 16
  refine Start.read (b := q.base) d.x d.nrows ?_ rfl ?_ ?_ ?_
  · exact (c.image r hm)
  · exact ptr 16
  · exact (reads c).nrows
  refine Start.read (b := q.base) d.x d.shift ?_ rfl ?_ ?_ ?_
  · exact (c.image r hm)
  · exact ptr 40
  · exact (reads c).shift
  refine Start.send (b := q.base) d.x d.putShift ?_ rfl ?_ rfl ?_
  · exact (c.image r hm)
  · exact sp 24
  refine Start.read (b := q.base) d.x d.ncols ?_ rfl ?_ ?_ ?_
  · exact (e.image r hm)
  · exact ptr 32
  · exact (reads e).ncols
  refine Start.send (b := q.base) d.x d.putNcols ?_ rfl ?_ rfl ?_
  · exact (e.image r hm)
  · exact sp 0
  refine Start.read (b := q.base) d.x d.cols ?_ rfl ?_ ?_ ?_
  · exact (g.image r hm)
  · exact ptr 24
  · exact (reads g).cols
  refine Start.send (b := q.base) d.x d.putCols ?_ rfl ?_ rfl ?_
  · exact (g.image r hm)
  · exact sp 8
  refine Start.read (b := q.base) d.x d.vec ?_ rfl ?_ ?_ ?_
  · exact (h.image r hm)
  · exact ptr 48
  · exact (reads h).vec
  refine Start.read (b := q.base) d.x d.dst ?_ rfl ?_ ?_ ?_
  · exact (h.image r hm)
  · exact ptr 56
  · exact (reads h).dst
  refine NovelBasis.Stack.regStep (b := q.base) d.x d.nop (h.image r hm) rfl ?_
  refine ⟨_,rfl,⟨rfl,start.stack,(start.keep 6 (by decide)).trans x,
    (start.keep 2 (by decide)).trans n,rfl,rfl,rfl⟩,h.image r hm,header r t.mem,
    start.keep Loc.mxcsr (by decide),h,?_⟩
  change ∀ a, Within a (q.sp+40) 56 → setupMem q t.mem a = _
  rw [start.mem]
  exact setupSaved r s

end Callers.Hinoki.BinaryWeights.Stack
