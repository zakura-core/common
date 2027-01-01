import Kernels.BinaryField.X86.WideArithmetic

namespace Kernels.BinaryField.X86.Wide
open Isa Isa.Core Machine Pcl Single Spec.F128

structure Prefix (s : State) (i : Nat) (m : Mem) : Prop where
  le : i ≤ (s.reg 6).toNat
  result : ∀ j, j < i → loadElement m (ptr (s.reg 2) j) =
    mul (loadElement s.mem (ptr (s.reg 7) j)) (s.reg 9 ++ s.reg 8)
  frame : ∀ a, ¬ Within a (s.reg 2) (16*i) → m a = s.mem a

theorem empty (s : State) : Prefix s 0 s.mem :=
  ⟨Nat.zero_le _,by intro j hj; omega,fun _ _ => rfl⟩

theorem ptr_add (x : W) (i k : Nat) : ptr x (i+k) = ptr x i + offset k := by
  simp only [ptr,offset,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem words (m : Mem) (x : W) (i : Nat) :
    (m.word (ptr x i) 32 1 ++ m.word (ptr x i) 32 0) = loadElement m (ptr x i) ∧
    (m.word (ptr x i) 32 3 ++ m.word (ptr x i) 32 2) = loadElement m (ptr x (i+1)) := by
  refine ⟨rfl,?_⟩
  rw [ptr_add]
  simp only [loadElement,Mem.word,BitVec.add_assoc]
  rfl

end Kernels.BinaryField.X86.Wide
