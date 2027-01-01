import Callers.Hinoki.NovelBasis.LinkedChecks

/-! Pass equal-length halves to the kernel and push the return PC.
The standard observer records the output base loaded from the stack. -/
namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine Kernels.BinaryField.X86

def push (q : Config) (m : Mem) := m.write (q.sp-8) 8 [q.ret]

def argTrace (q : Config) : List Event :=
  let pc := fun i => q.base + BitVec.ofNat 64 (argsAt q.avx+i)
  [quiet (pc 0),quiet (pc 3),⟨pc 7,q.sp+128,8,false,[q.p]⟩,quiet (pc 15),
    quiet (pc 18),quiet (pc 21),⟨pc 24,q.sp-8,8,true,[]⟩]

structure Invoke (q : Config) (i : Nat) (s t : State) (off : W := targetOffset q.avx) : Prop where
  pc : t.rip = q.base + off
  stack : t.reg 4 = q.sp-8
  src : t.reg 7 = q.p
  dst : t.reg 2 = Pcl.ptr q.p (2^i)
  len : t.reg 6 = BitVec.ofNat 64 (2^i)
  equal : t.reg 1 = t.reg 6
  factor : t.reg 9 ++ t.reg 8 = q.factor i
  mem : t.mem = push q s.mem
  kept : ∀ r ∈ [3,5,12,13,14,15,Loc.mxcsr], t.reg r = s.reg r

variable {off : W} {I : Image} {s t : State} {q : Config} {i : Nat} {u : Choices} {bmi : Bool}

private theorem loadPtr {es : List Event} {P : State → Prop}
    (h : Args I q.avx off) (hm : I.In q.base s.mem)
    (pc : s.rip = q.base+BitVec.ofNat 64 (argsAt q.avx+7))
    (sp : s.reg 4 = q.sp) (ptr : s.mem.word (q.sp+128) 8 0 = q.p)
    (k : Scan.Runs bmi
      ⟨fun l => if l = 7 then q.p else s.reg l,s.mem,q.base+BitVec.ofNat 64 (argsAt q.avx+15)⟩
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (⟨q.base+BitVec.ofNat 64 (argsAt q.avx+7),q.sp+128,8,false,[q.p]⟩ :: es) P := by
  refine Pcl.next (Scan.atOffset bmi h.x h.out hm pc ?_) k
  simp only [loadStack,Micro.step,Nat.mod_one,List.map_cons,List.map_nil,List.append_nil,
    E.add,E.op2,E.reg,E.m,E.c,E.eval,Src.eval,Op.eval,sp,pc,ite_true,ptr]
  rfl

private theorem directCall {P : State → Prop}
    (h : Args I q.avx off) (hm : I.In q.base s.mem)
    (pc : s.rip = q.base+BitVec.ofNat 64 (argsAt q.avx+24)) (sp : s.reg 4 = q.sp)
    (k : P ⟨fun l => if l = 4 then q.sp-8 else s.reg l,push q s.mem,q.base + off⟩) :
    Scan.Runs bmi s u [⟨q.base+BitVec.ofNat 64 (argsAt q.avx+24),q.sp-8,8,true,[]⟩] P := by
  refine Pcl.next (Scan.atOffset bmi h.x h.call hm pc ?_) ⟨_,rfl,k⟩
  let nx := q.base + BitVec.ofNat 64 (argsAt q.avx+24+5)
  let d := off - BitVec.ofNat 64 (argsAt q.avx+24+5)
  have addr : nx + d = q.base + off := by
    unfold nx d
    rw [BitVec.add_assoc,BitVec.add_comm _ (off - _),BitVec.sub_add_cancel]
  have ret : nx = q.ret := by unfold nx Config.ret; cases q.avx <;> rfl
  simp only [direct,X86.pushWord,Micro.step,Nat.mod_one]
  change some ((⟨fun l => if l = 4 then s.reg 4-8 else s.reg l,
    s.mem.write (s.reg 4-8) 8 [nx],nx+d⟩ : State),(⟨s.rip,s.reg 4-8,8,true,[]⟩ : Event)) = _
  rw [addr,ret,pc,sp]; rfl

private theorem half (eq : s.reg 6 = BitVec.ofNat 64 (2^i))
    (double : s.reg 0 = BitVec.ofNat 64 (2^(i+1))) : s.reg 0 - s.reg 6 = s.reg 6 := by
  rw [double,eq,Nat.pow_succ,Nat.mul_two,BitVec.ofNat_add,BitVec.add_sub_cancel]

private theorem scaleEq (eq : s.reg 6 = BitVec.ofNat 64 (2^i)) (p : W) :
    (s.reg 6 <<< (4 : Nat)) + p = Pcl.ptr p (2^i) := by
  rw [BitVec.add_comm,Pcl.ptr,eq]
  congr 1
  rw [Pcl.offset,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mul_comm,Nat.mul_mod_mod]

theorem call (h : Args I q.avx off) (safe : Safe I q)
    (pc : s.rip = q.base+BitVec.ofNat 64 (argsAt q.avx)) (st : Stable q s.mem)
    (sp : s.reg 4 = q.sp) (len : s.reg 6 = BitVec.ofNat 64 (2^i))
    (double : s.reg 0 = BitVec.ofNat 64 (2^(i+1))) (factor : s.reg 9 ++ s.reg 8 = q.factor i)
    (mode : Bool) (choices : Choices) :
    Scan.Runs mode s choices (argTrace q) (fun t => Invoke q i s t off) := by
  have hm := st.image safe
  unfold argTrace
  refine Wide.reg h.x h.copy hm pc ?_
  refine Wide.reg (b := q.base) h.x h.shl hm rfl ?_
  refine loadPtr h hm rfl sp ((st.slot safe (by decide)).trans safe.outStack) ?_
  refine Wide.reg (b := q.base) h.x h.dst hm rfl ?_
  refine Wide.reg (b := q.base) h.x h.sub hm rfl ?_
  refine Wide.reg (b := q.base) h.x h.len hm rfl ?_
  refine directCall h hm rfl sp ⟨rfl,rfl,rfl,scaleEq len _,len,half len double,factor,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with e|e|e|e|e|e|e <;> subst r <;> rfl

theorem pushed (q : Config) (m : Mem) : (push q m).word (q.sp-8) 8 0 = q.ret := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega),push,Mem.write,BitVec.add_comm (q.sp-8),
    BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  rw [Nat.mul_zero,Nat.zero_add]

end Callers.Hinoki.NovelBasis.Linked
