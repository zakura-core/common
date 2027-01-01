import Kernels.BinaryField.X86.Single
import Machine.X86.SliceGuard

/-! The incoming SP is 120 bytes above the loop SP. The first six
instructions save the callee-preserved registers. Each later fetch
still sees the same code after the preceding writes. -/
namespace Callers.Hinoki.NovelBasis.Stack
open Isa Isa.Core Machine Kernels.BinaryField.X86

structure Layout (I : Image) : Prop where
  x : I.a64 = false
  bp : Scan.Decodes I 0 1 (X86.pushWord (.reg 5) .fall)
  p15 : Scan.Decodes I 1 2 (X86.pushWord (.reg 15) .fall)
  p14 : Scan.Decodes I 3 2 (X86.pushWord (.reg 14) .fall)
  p13 : Scan.Decodes I 5 2 (X86.pushWord (.reg 13) .fall)
  p12 : Scan.Decodes I 7 2 (X86.pushWord (.reg 12) .fall)
  bx : Scan.Decodes I 9 1 (X86.pushWord (.reg 3) .fall)
  sub : Scan.Decodes I 10 4 (regs (SliceGuard.reserve 72))

structure Room (I : Image) (b sp : W) : Prop where
  code : b.toNat + I.bytes.length ≤ 2^64
  fits : sp.toNat + 144 ≤ 2^64
  sep : Apart b I.bytes.length sp 120

def loc (p : W) (i : Nat) := p + BitVec.ofNat 64 i
def write (m : Mem) (p : W) (i : Nat) (v : W) := m.write (loc p i) 8 [v]

variable {sp b : W} {I : Image} {m : Mem} {i j : Nat}

theorem atLoc (fits : sp.toNat + 144 ≤ 2^64) (hi : i ≤ 136) :
    (loc sp i).toNat = sp.toNat + i := by
  rw [loc,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

theorem outside (fits : sp.toNat + 144 ≤ 2^64) (hi : i ≤ 112)
    (v : W) {a : W} (out : a.toNat < sp.toNat + i ∨ sp.toNat + i + 8 ≤ a.toNat) :
    write m sp i v a = m a := by
  apply SliceGuard.write_out
  · rw [atLoc fits (by omega)]; omega
  · rw [Within,atLoc fits (by omega)]; omega

theorem mapped (r : Room I b sp) (hm : I.In b m) (hi : i ≤ 112) (v : W) :
    I.In b (write m sp i v) := by
  intro k x hx
  refine (outside r.fits hi v ?_).trans (hm k x hx)
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  have fit := r.code
  have sep := r.sep
  unfold Apart at sep
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem read_same (m : Mem) (p v : W) : (m.write p 8 [v]).word p 8 0 = v := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega)]
  have e : p + BitVec.ofNat 64 (8 * 0 + j) - p = BitVec.ofNat 64 j := by
    rw [BitVec.add_comm,BitVec.add_sub_cancel,Nat.zero_add]
  simp only [Mem.write,e,BitVec.toNat_ofNat]
  rw [ite_eq_left (by omega),Nat.mod_eq_of_lt (show j < 2^64 by omega)]

theorem read_other (fits : sp.toNat + 144 ≤ 2^64) (hi : i ≤ 112) (hj : j ≤ 136)
    (sep : i+8 ≤ j ∨ j+8 ≤ i) (v : W) :
    (write m sp i v).word (loc sp j) 8 0 = m.word (loc sp j) 8 0 := by
  apply Abi.word_congr
  intro k hk _
  apply outside fits hi
  rw [BitVec.toNat_add,atLoc fits hj,BitVec.toNat_ofNat]
  omega

def saves (s : State) (sp : W) :=
  write (write (write (write (write (write s.mem sp 112 (s.reg 5)) sp 104 (s.reg 15))
    sp 96 (s.reg 14)) sp 88 (s.reg 13)) sp 80 (s.reg 12)) sp 72 (s.reg 3)

def events (b sp : W) : List Event := [
  ⟨b+BitVec.ofNat 64 0,sp+112,8,true,[]⟩,⟨b+1,sp+104,8,true,[]⟩,⟨b+3,sp+96,8,true,[]⟩,
  ⟨b+5,sp+88,8,true,[]⟩,⟨b+7,sp+80,8,true,[]⟩,⟨b+9,sp+72,8,true,[]⟩,quiet (b+10)]

def pushed (s : State) (nx sp : W) (i : Nat) (r : Loc) : State :=
  ⟨fun l => if l = 4 then loc sp i else s.reg l,write s.mem sp i (s.reg r),nx⟩

theorem push {s : State} {u : Choices} {a n : Nat} {r : Loc}
    {bmi : Bool} {es : List Event} {P : State → Prop} (x : I.a64 = false)
    (d : Scan.Decodes I a n (X86.pushWord (.reg r) .fall))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (addr : s.reg 4 = loc sp (i+8))
    (k : Scan.Runs bmi (pushed s (b+BitVec.ofNat 64 (a+n)) sp i r)
      (fun l => u (l+1)) es P) :
    Scan.Runs bmi s u (⟨b+BitVec.ofNat 64 a,loc sp i,8,true,[]⟩ :: es) P := by
  have e : s.reg 4 - 8 = loc sp i := by
    rw [addr,loc,BitVec.ofNat_add,← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _
  refine Single.next (Scan.atOffset bmi x d hm pc ?_) k
  unfold pushed write
  rw [← e,← pc]
  simp only [X86.pushWord,Micro.step,Nat.mod_one]
  rfl

theorem regStep {s : State} {u : Choices} {a n : Nat}
    {bmi : Bool} {es : List Event} {P : State → Prop} {sets : List (Loc × E)} {undef : List Loc}
    (x : I.a64 = false) (d : Scan.Decodes I a n (regs sets undef))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (update s (b+BitVec.ofNat 64 (a+n)) (u 0) sets undef)
      (fun l => u (l+1)) es P) :
    Scan.Runs bmi s u (quiet (b+BitVec.ofNat 64 a) :: es) P := by
  refine Single.next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x d hm pc rfl

structure Post (I : Image) (b sp : W) (s t : State) : Prop where
  pc : t.rip = b+14
  stack : t.reg 4 = sp
  mem : t.mem = saves s sp
  image : I.In b t.mem
  keep : ∀ l : Loc, l ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg l = s.reg l

theorem start {s : State} (d : Layout I) (r : Room I b sp) (hm : I.In b s.mem)
    (pc : s.rip = b) (stack : s.reg 4 = sp+120) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (events b sp) (Post I b sp s) := by
  have m1 := mapped r hm (i := 112) (by decide) (s.reg 5)
  have m2 := mapped r m1 (i := 104) (by decide) (s.reg 15)
  have m3 := mapped r m2 (i := 96) (by decide) (s.reg 14)
  have m4 := mapped r m3 (i := 88) (by decide) (s.reg 13)
  have m5 := mapped r m4 (i := 80) (by decide) (s.reg 12)
  have m6 := mapped r m5 (i := 72) (by decide) (s.reg 3)
  unfold events
  rw [show b = b + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at pc
  refine push (b := b) (sp := sp) (i := 112) d.x d.bp hm pc stack ?_
  refine push (b := b) (sp := sp) (i := 104) d.x d.p15 m1 rfl rfl ?_
  refine push (b := b) (sp := sp) (i := 96) d.x d.p14 m2 rfl rfl ?_
  refine push (b := b) (sp := sp) (i := 88) d.x d.p13 m3 rfl rfl ?_
  refine push (b := b) (sp := sp) (i := 80) d.x d.p12 m4 rfl rfl ?_
  refine push (b := b) (sp := sp) (i := 72) d.x d.bx m5 rfl rfl ?_
  refine regStep (b := b) d.x d.sub m6 rfl ⟨_,rfl,rfl,?_,rfl,m6,?_⟩
  · exact BitVec.add_sub_cancel sp 72
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    obtain ⟨h4,cf,ofl,zf,sf⟩ := hl
    simp only [update,SliceGuard.reserve,pushed,X86.subFlags,X86.zs,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append,setAll,h4,cf,ofl,zf,sf,ite_false]
end Callers.Hinoki.NovelBasis.Stack
