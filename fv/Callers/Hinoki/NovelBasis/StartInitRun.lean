import Callers.Hinoki.NovelBasis.StartInit
import Callers.Hinoki.NovelBasis.FactorSteps

namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

variable {I : Image} {b sp : W} {s : State} {avx : Bool}

private theorem clearStep {a r : Nat} {es : List Event} {P : State → Prop}
    {u : Choices} {bmi : Bool} (x : I.a64 = false)
    (d : Scan.Decodes I a 3 (regs (clear r))) (hm : I.In b s.mem)
    (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (update s (b+BitVec.ofNat 64 (a+3)) (u 0)
      ((r,.c 0) :: X86.logicFlags 32 (.c 0)) []) (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (quiet (b+BitVec.ofNat 64 a) :: es) P := by
  refine Stack.regStep x d hm pc ?_
  simp only [clear,update,E.xor,E.op2,E.c,E.eval,Op.eval,BitVec.xor_self,
    X86.logicFlags,X86.zs,List.map_cons,List.map_nil,E.ext,E.op1,E.trunc,ite_eq_left (show 32 < 64 by decide)]
  exact k

theorem initRun (h : Layout I avx) (r : Stack.Room I b sp)
    (hm : I.In b s.mem) (pc : s.rip = b+83) (stack : s.reg 4 = sp)
    (align : sp.toNat % 16 = 0) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (initTrace b sp) (Init avx b sp s) := by
  have st : Factor.Stack I b sp :=
    ⟨r.code,align,by have := r.fits; omega,by have := r.sep; unfold Apart at *; omega⟩
  subst sp
  unfold initTrace
  refine clearStep h.stack.x h.init hm pc ?_
  refine Stack.regStep (b := b) (sets := [(0,(E.c 0x87).ext 0 32)]) (undef := [])
    h.stack.x h.imm ?_ rfl ?_
  · exact hm
  cases avx
  · refine Stack.regStep (b := b) (sets := [(.v 4 0,.reg 0),(.v 4 1,.c 0)]) (undef := [])
      h.stack.x h.residue ?_ rfl ?_
    · exact hm
    refine clearStep (b := b) h.stack.x h.offset ?_ rfl ?_
    · exact hm
    refine Factor.write (b := b) (off := 16) (d := 4) h.stack.x h.store ?_ rfl ?_
      (by decide) (by decide) ?_
    · exact hm
    · exact st
    intro mem img
    refine Stack.regStep (b := b) (sets := []) (undef := []) h.stack.x h.nop ?_ rfl ?_
    · exact img
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h|h|h|h|h|h|h <;> subst l <;> rfl
  · refine Single.vector (b := b) (d := 5) (lo := .reg 0) (hi := .c 0)
      h.stack.x h.residue ?_ rfl ?_
    · exact hm
    refine clearStep (b := b) h.stack.x h.offset ?_ rfl ?_
    · exact hm
    refine Factor.write (b := b) (off := 16) (d := 5) h.stack.x h.store ?_ rfl ?_
      (by decide) (by decide) ?_
    · exact hm
    · exact st
    intro mem img
    refine Stack.regStep (b := b) (sets := []) (undef := []) h.stack.x h.nop ?_ rfl ?_
    · exact img
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h|h|h|h|h|h|h <;> subst l <;> rfl
end Callers.Hinoki.NovelBasis.Start
