import Artifacts.HinokiSelfCheck.ShiftedAvxLoop
import Kernels.BinaryField.X86.Odd

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

private def release :=
  let v := E.add (.reg 4) (.c 24)
  (4,v) :: X86.addFlags 64 (.reg 4) (.c 24) (.c 0) v

def exitTrace (b sp : W) (n : Nat) : List Event :=
  if n = 1 then [quiet (b+215),⟨b+219,sp,8,false,[]⟩]
  else [quiet (b+579),quiet (b+583),⟨b+586,sp,8,false,[]⟩]

theorem leave {s : State} {b : W} {n : Nat} (hm : avx2.In b s.mem)
    (pc : s.rip = if n = 1 then b+215 else b+579) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (exitTrace b (s.reg 4+24) n) (fun z =>
      z.rip = s.mem.word (s.reg 4+24) 8 0 ∧ z.reg 4 = (s.reg 4+24)+8 ∧ z.mem = s.mem ∧
      ∀ r : Loc, Wide.Protected r → r ≠ 4 → z.reg r = s.reg r) := by
  have rel : Scan.Decodes avx2 215 4 (regs release) := by decide +kernel
  have ret : Scan.Decodes avx2 219 1 Odd.ret := by decide +kernel
  have rel' : Scan.Decodes avx2 579 4 (regs release) := by decide +kernel
  have clear : Scan.Decodes avx2 583 3 (regs Odd.clear) := by decide +kernel
  have ret' : Scan.Decodes avx2 586 1 Odd.ret := by decide +kernel
  unfold exitTrace
  split <;> rename_i e
  · rw [ite_eq_left e] at pc
    let v := update s (b+219) (u 0) release []
    let z : State := ⟨fun l => if l = 4 then v.reg 4 + 8 else v.reg l,v.mem,
      v.mem.word (v.reg 4) 8 0⟩
    refine Wide.reg layout.x rel hm pc ?_
    refine Pcl.next (t := z) (Scan.atOffset bmi layout.x ret (base := b) hm rfl ?_)
      ⟨z,rfl,rfl,rfl,rfl,?_⟩
    · simp only [Odd.ret,Micro.step,Nat.mod_one]
      rfl
    · intro r hr ne
      simp only [Wide.Protected,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | rfl | contradiction
  · rw [ite_eq_right e] at pc
    let v := update s (b+583) (u 0) release []
    let t := update v (b+586) (u 1) Odd.clear []
    let z : State := ⟨fun l => if l = 4 then t.reg 4 + 8 else t.reg l,t.mem,
      t.mem.word (t.reg 4) 8 0⟩
    refine Wide.reg layout.x rel' hm pc ?_
    refine Wide.reg (b := b) layout.x clear hm rfl ?_
    refine Pcl.next (t := z) (Scan.atOffset bmi layout.x ret' (base := b) hm rfl ?_)
      ⟨z,rfl,rfl,rfl,rfl,?_⟩
    · simp only [Odd.ret,Micro.step,Nat.mod_one]
      rfl
    · intro r hr ne
      simp only [Wide.Protected,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | rfl | contradiction

end Artifacts.HinokiSelfCheck.ShiftedAvx
