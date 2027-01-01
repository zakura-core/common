import Artifacts.HinokiSelfCheck.Example
import Artifacts.HinokiSelfCheck.ShiftedCallerReady

/-! Concrete entry states at both linked function addresses. Four expansion
stages exercise lengths 1, 2, 4, and 8. The caller, scalar kernel, read-only constant and data all share the initial memory. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages
open Isa Isa.Core Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis.Linked

namespace CallerExample

open Example

private def data : Mem := fun a =>
  if a = ShiftedImages.residue then 0x87 else match a.toNat with
  | 0x20001 => 0x20
  | 0x20002 => 2
  | 0x20008 => 4
  | 0x20011 => 0x30
  | 0x20012 => 2
  | 0x20018 => 4
  | 0x22000 | 0x23000 => 1
  | 0x22010 | 0x23010 => 2
  | 0x22020 | 0x23020 => 4
  | 0x22030 | 0x23030 => 8
  | 0x8007a => 5
  | 0x80082 => 3
  | 0x80088 => 16
  | _ => 0

private def reg : Loc → W
  | 1 => 0xa0123456
  | 2 => 0x1234
  | 4 => 0x80078
  | 6 => 4
  | 7 => 0x20000
  | 8 => 0x0123456789abcdef
  | 9 => 0xfedcba9876543210
  | _ => 0

private def input (avx : Bool) : State :=
  if avx then
    ⟨reg,place novelAvx novelAvxPC (place avx2 avx2PC data),novelAvxPC⟩
  else
    ⟨reg,place novelPcl novelPclPC (place pclmul pclmulPC data),novelPclPC⟩

private def cfg (avx : Bool) : Config :=
  let s := input avx
  let q : Config :=
    ⟨avx,s.rip,0x80000,0x30000,0x23000,0x22000,4,4,4,s.reg 1 ++ s.reg 2,s.mem,0⟩
  { q with initial := callerMem q s }

local instance (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

private theorem calleePcl : ArrayReady pclmul (novelTarget (cfg false)) (cfg false).p
    ((cfg false).sp-8) (cfg false).cap (input false).mem := by
  have u := Example.loaded novelPcl novelPclPC (p := pclmulPC) (I := pclmul)
    (by decide +kernel) (by decide +kernel)
    (mapped pclmul pclmulPC data (by decide +kernel))
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_,u,⟨?_,?_,?_⟩,?_⟩
  all_goals decide +kernel

private theorem calleeAvx : AvxArray (novelTarget (cfg true)) (cfg true).p
    ((cfg true).sp-8) (cfg true).cap (input true).mem := by
  have u := Example.loaded novelAvx novelAvxPC (p := avx2PC) (I := avx2)
    (by decide +kernel) (by decide +kernel) (mapped avx2 avx2PC data (by decide +kernel))
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_,?_,u,⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_⟩
  all_goals decide +kernel

private theorem code (avx : Bool) :
    (novelImage (cfg avx)).In (cfg avx).base (input avx).mem := by
  cases avx
  · exact mapped novelPcl novelPclPC (place pclmul pclmulPC data) (by decide +kernel)
  · exact mapped novelAvx novelAvxPC (place avx2 avx2PC data) (by decide +kernel)

private theorem possible (avx : Bool) : CallerReady (cfg avx) (input avx) := by
  refine {
    pc := rfl, stack := ?_, log := ?_, point := rfl, mx := ?_
    lenStack := ?_, outStack := ?_, reads := ⟨?_,?_,?_,?_⟩
    objFit := ?_, objStack := ?_, objArray := ?_
    positive := ?_, small := ?_, il := ?_, nl := ?_, ib := ?_, nb := ?_
    low := ?_, high := ?_, align := ?_, array := ⟨?_,?_⟩
    inverses := ⟨?_,?_⟩, normalizers := ⟨?_,?_⟩
    stackArray := ?_, invStack := ?_, normStack := ?_, invArray := ?_, normArray := ?_
    image := code avx, code := ?_, codeStack := ?_, codeArray := ?_
    avx := ?avx, pcl := ?pcl, callee := ?_, constant := ?_, initial := rfl }
  case avx => change avx = true → _; rintro rfl; exact calleeAvx
  case pcl => change avx = false → _; rintro rfl; exact calleePcl
  all_goals cases avx <;> decide +kernel

end CallerExample

theorem callerPossible (avx : Bool) :
    ∃ q s, CallerReady q s ∧ q.avx = avx ∧
      q.base = (if avx then novelAvxPC else novelPclPC) ∧ q.log = 4 ∧
      q.weight = 0xfedcba98765432100123456789abcdef#128 := by
  have h := CallerExample.possible avx
  refine ⟨_,_,h,rfl,?_,rfl,h.weight.trans ?_⟩
  all_goals cases avx <;> rfl

end Artifacts.HinokiSelfCheck.Shifted
