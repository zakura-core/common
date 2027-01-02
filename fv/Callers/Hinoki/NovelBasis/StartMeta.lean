import Callers.Hinoki.NovelBasis.StartSeed

namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

structure Tables where
  inv : W
  norm : W
  ilen : W
  nlen : W

structure Reads (t : Tables) (m : Mem) (obj : W) : Prop where
  norm : m.word (obj+0) 8 0 = t.norm
  nlen : m.word (obj+8) 8 0 = t.nlen
  inv : m.word (obj+16) 8 0 = t.inv
  ilen : m.word (obj+24) 8 0 = t.ilen

theorem Reads.write {t : Tables} {m : Mem} {obj p : W} (h : Reads t m obj)
    (fits : obj.toNat + 32 ≤ 2^64) (fit : p.toNat + 8 ≤ 2^64)
    (apart : Apart obj 32 p 8) (v : W) : Reads t (m.write p 8 [v]) obj := by
  have keep (d : W) (hd : d.toNat ≤ 24) :
      (m.write p 8 [v]).word (obj+d) 8 0 = m.word (obj+d) 8 0 := by
    apply Abi.word_congr
    intro k hk _
    apply SliceGuard.write_out _ _ _ _ fit
    unfold Apart at apart
    simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  constructor
  · rw [keep _ (by decide),h.norm]
  · rw [keep _ (by decide),h.nlen]
  · rw [keep _ (by decide),h.inv]
  · rw [keep _ (by decide),h.ilen]

def metaMem (m : Mem) (sp : W) (t : Tables) (avx : Bool) :=
  if avx then Stack.write (Stack.write m sp 8 t.ilen) sp 0 t.nlen
  else Stack.write (Stack.write m sp 0 t.ilen) sp 8 t.inv

def metaTrace (b sp obj : W) (t : Tables) (avx : Bool) : List Event :=
  [quiet (b+56),⟨b+59,obj+24,8,false,[t.ilen]⟩] ++
  if avx then
    [⟨b+63,sp+8,8,true,[]⟩,⟨b+68,obj+16,8,false,[t.inv]⟩,⟨b+72,obj+0,8,false,[t.norm]⟩,
     ⟨b+75,obj+8,8,false,[t.nlen]⟩,⟨b+79,sp+0,8,true,[]⟩]
  else
    [⟨b+63,sp+0,8,true,[]⟩,⟨b+67,obj+16,8,false,[t.inv]⟩,⟨b+71,sp+8,8,true,[]⟩,
     ⟨b+76,obj+0,8,false,[t.norm]⟩,⟨b+79,obj+8,8,false,[t.nlen]⟩]

structure Meta (I : Image) (b sp : W) (t : Tables) (avx : Bool) (s z : State) : Prop where
  pc : z.rip = b+83
  mem : z.mem = metaMem s.mem sp t avx
  image : I.In b z.mem
  stack : z.reg 4 = sp
  hi : z.reg (high avx) = s.reg 1
  lo : z.reg 2 = s.reg 2
  lim : z.reg (limit avx) = s.reg (limit avx)
  norm : z.reg 14 = t.norm
  table : z.reg 3 = if avx then t.inv else t.nlen
  mx : z.reg Loc.mxcsr = s.reg Loc.mxcsr

theorem loadMeta {I : Image} {b sp obj : W} {s : State} {t : Tables} {avx : Bool}
    (d : Layout I avx) (r : Stack.Room I b sp) (hm : I.In b s.mem) (pc : s.rip = b+56)
    (stack : s.reg 4 = sp) (self : s.reg 7 = obj) (data : Reads t s.mem obj)
    (fits : obj.toNat + 32 ≤ 2^64) (sep : Apart obj 32 sp 16)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 7 u s = some (z,metaTrace b sp obj t avx) ∧ Meta I b sp t avx s z := by
  have after {m : Mem} (base : Reads t m obj) {i : Nat} (hi : i ≤ 8) (v : W) :
      Reads t (Stack.write m sp i v) obj := by
    apply base.write fits
    · rw [Stack.atLoc r.fits (by omega)]; have := r.fits; omega
    · unfold Apart at *
      rw [Stack.atLoc r.fits (by omega)]; omega
  cases avx
  · have m1 := Stack.mapped r hm (i := 0) (by decide) t.ilen
    have m2 := Stack.mapped r m1 (i := 8) (by decide) t.inv
    have data1 := after data (i := 0) (by decide) t.ilen
    have data2 := after data1 (i := 8) (by decide) t.inv
    change Scan.Runs bmi s u (metaTrace b sp obj t false) (Meta I b sp t false s)
    simp only [metaTrace,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
    refine copy d.stack.x d.point hm pc ?_
    refine read (b := b) d.stack.x d.ilen ?_ rfl ?_ ?_ ?_
    · exact hm
    · exact congrArg (· + 24) self
    · exact data.ilen
    refine send (b := b) d.stack.x d.first ?_ rfl ?_ (v := t.ilen) rfl ?_
    · exact hm
    · exact congrArg (· + 0) stack
    refine read (b := b) d.stack.x d.inv ?_ rfl ?_ ?_ ?_
    · exact m1
    · exact congrArg (· + 16) self
    · exact data1.inv
    refine send (b := b) d.stack.x (a := 71) (n := 5) (r := 4) (o := 8) (d := 0)
      d.mid ?_ rfl ?_ (v := t.inv) rfl ?_
    · exact m1
    · exact congrArg (· + 8) stack
    refine read (b := b) (r := 7) (d := 14) (o := 0) d.stack.x d.third ?_ rfl ?_ ?_ ?_
    · exact m2
    · exact congrArg (· + 0) self
    · exact data2.norm
    refine read (b := b) (r := 7) (d := 3) (o := 8) d.stack.x d.last ?_ rfl ?_ ?_ ?_
    · exact m2
    · exact congrArg (· + 8) self
    · exact data2.nlen
    exact ⟨_,rfl,rfl,rfl,m2,stack,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have m1 := Stack.mapped r hm (i := 8) (by decide) t.ilen
    have m2 := Stack.mapped r m1 (i := 0) (by decide) t.nlen
    have data1 := after data (i := 8) (by decide) t.ilen
    change Scan.Runs bmi s u (metaTrace b sp obj t true) (Meta I b sp t true s)
    simp only [metaTrace,ite_true,List.cons_append,List.nil_append]
    refine copy d.stack.x d.point hm pc ?_
    refine read (b := b) d.stack.x d.ilen ?_ rfl ?_ ?_ ?_
    · exact hm
    · exact congrArg (· + 24) self
    · exact data.ilen
    refine send (b := b) d.stack.x d.first ?_ rfl ?_ (v := t.ilen) rfl ?_
    · exact hm
    · exact congrArg (· + 8) stack
    refine read (b := b) d.stack.x d.inv ?_ rfl ?_ ?_ ?_
    · exact m1
    · exact congrArg (· + 16) self
    · exact data1.inv
    refine read (b := b) (a := 72) (n := 3) (r := 7) (d := 14) (o := 0)
      d.stack.x d.mid ?_ rfl ?_ ?_ ?_
    · exact m1
    · exact congrArg (· + 0) self
    · exact data1.norm
    refine read (b := b) (r := 7) (d := 0) (o := 8) d.stack.x d.third ?_ rfl ?_ ?_ ?_
    · exact m1
    · exact congrArg (· + 8) self
    · exact data1.nlen
    refine send (b := b) (r := 4) (d := 0) (o := 0) d.stack.x d.last ?_ rfl ?_ (v := t.nlen) rfl ?_
    · exact m1
    · exact congrArg (· + 0) stack
    exact ⟨_,rfl,rfl,rfl,m2,stack,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Callers.Hinoki.NovelBasis.Start
