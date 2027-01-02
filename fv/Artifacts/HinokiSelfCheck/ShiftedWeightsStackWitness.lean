import Artifacts.HinokiSelfCheck.Example
import Artifacts.HinokiSelfCheck.ShiftedWeightsStackReady

/-! An initial state for each linked closure. A range beginning at row
one crosses two column boundaries. The calls have lengths 7, 8 and 1. -/
namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open ShiftedImages
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.BinaryWeights

namespace Witness
open Example

private def contents : Mem := fun a =>
  if a = ShiftedImages.residue then 0x87 else match a.toNat with
  | 0x20001 => 0x10
  | 0x20009 => 0x20
  | 0x20010 => 8
  | 0x20019 => 0x30
  | 0x20020 => 3
  | 0x20028 => 8
  | 0x20029 => 0x10
  | 0x20031 => 0x40
  | 0x20038 | 0x20039 => 0x10
  | 0x20002 | 0x2000a | 0x2001a | 0x2002a | 0x20032 | 0x2003a => 2
  | 0x21000 => 7
  | 0x21008 => 3
  | 0x21010 => 2
  | 0x22000 | 0x23000 => 1
  | 0x22010 | 0x23010 => 2
  | 0x22020 | 0x23020 => 4
  | 0x22030 => 8
  | 0x22040 => 16
  | 0x22050 => 32
  | 0x22060 => 64
  | 0x22070 => 128
  | 0x24000 | 0x24010 => 20
  | 0x2400a => 3
  | 0x8005a => 5
  | _ => 0

private def reg : Loc → W
  | 2 => 16
  | 4 => 0x80058
  | 6 => 1
  | 7 => 0x20000
  | _ => 0

private def input (avx : Bool) : State :=
  if avx then
    ⟨reg,place weightsAvx weightsAvxPC (place avx2 avx2PC contents),weightsAvxPC⟩
  else
    ⟨reg,place pclmul pclmulPC (place weightsPcl weightsPclPC contents),weightsPclPC⟩

private def cfg (avx : Bool) : Config :=
  ⟨avx,(input avx).rip,0x80000,0x22000,0x23000,0x30000,0x24000,0x21010,0x21000,0x21008,3,3,20⟩

local instance (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

private theorem loaded (avx : Bool) : Loaded (cfg avx) (input avx).mem := by
  cases avx
  · refine ⟨⟨?_,?_,?_,?_⟩,
      mapped pclmul pclmulPC (place weightsPcl weightsPclPC contents) (by decide +kernel),?_,?_⟩
    all_goals first | decide +kernel | intro e; contradiction
  · have a := Example.loaded weightsAvx weightsAvxPC (p := avx2PC) (I := avx2)
      (by decide +kernel) (by decide +kernel) (mapped avx2 avx2PC contents (by decide +kernel))
    refine ⟨⟨?_,?_,?_,?_⟩,a,fun _ => ⟨?_,?_,?_,?_⟩,fun _ => ?_⟩
    all_goals decide +kernel

private theorem code (avx : Bool) : (image (cfg avx)).In (cfg avx).base (input avx).mem := by
  cases avx
  · exact Example.loaded pclmul pclmulPC (p := weightsPclPC) (I := weightsPcl)
      (by decide +kernel) (by decide +kernel)
      (mapped weightsPcl weightsPclPC contents (by decide +kernel))
  · exact mapped weightsAvx weightsAvxPC (place avx2 avx2PC contents) (by decide +kernel)

private theorem possible (avx : Bool) : Ready (cfg avx) 1 16 2 (input avx) := by
  refine {
    pc := rfl, stack := ?_, bitReg := ?_, length := ?_
    fixed := ⟨?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,
      ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    bounds := ⟨?_,?_,?_,?_⟩, room := ⟨?_,?_,?_,?_⟩, code := ⟨?_,?_,?_,?_⟩
    mapped := code avx, loaded := loaded avx, inputs := ⟨?_,?_,?_,?_⟩, ptr := ?_
    fields := ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩, objFit := ?_, objStack := ?_
    callee := ⟨?_,?_⟩, rows := ?_, cols := ?_, mask := ?_, shift := ?_, vec := ?_
    slots := ?_, dstStack := ?_ }
  all_goals cases avx <;> decide +kernel

end Witness

theorem possible (avx : Bool) :
    ∃ q s, Ready q 1 16 2 s ∧ q.avx = avx ∧ q.base = (if avx then weightsAvxPC else weightsPclPC) ∧
      q.count 1 16 = 7 ∧ q.count 8 9 = 8 ∧ q.count 16 1 = 1 := by
  refine ⟨_,_,Witness.possible avx,rfl,?_,?_,?_,?_⟩
  all_goals cases avx <;> decide +kernel

end Artifacts.HinokiSelfCheck.Shifted.Weights
