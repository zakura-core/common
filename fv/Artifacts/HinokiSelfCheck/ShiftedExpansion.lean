import Artifacts.HinokiSelfCheck.ShiftedStages
import Callers.Hinoki.NovelBasis.X86Calls

/-! Both linked kernels, including all tail cases, implement expansion
with an abstract caller. Between calls the caller prepares registers.
The arithmetic and memory effects of each kernel are executions. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86 Spec.F128
open Callers.Hinoki.NovelBasis.X86

variable {b p sp : W} {cap log : Nat} {m : Mem}

theorem pclKernel : Kernel (PclValid b) pclCost (pclTrace b) := by
  intro s h bmi u
  obtain ⟨z,run,r⟩ := pclAll h bmi u
  exact ⟨z,run,r.result,r.frame⟩

theorem avxKernel : Kernel (ShiftedAvx.Valid b) ShiftedAvx.steps (ShiftedAvx.trace b) := by
  intro s h bmi u
  obtain ⟨z,run,r⟩ := ShiftedAvx.All h bmi u
  exact ⟨z,run,r.result,r.frame⟩

theorem pclExpansion (h : ArrayReady pclmul b p sp cap m) (fits : 2^log ≤ cap)
    (weight : Element) (factor : Nat → Element) (bmi : Bool) (u : Nat → Choices) :
    ∃ out, Result (PclValid b) pclCost (pclTrace b) b p sp cap m weight factor bmi u log out :=
  correct pclKernel h.layout fits (fun _ lt _ f => pclStage h fits lt f) weight bmi u

theorem avxExpansion (h : AvxArray b p sp cap m) (fits : 2^log ≤ cap)
    (weight : Element) (factor : Nat → Element) (bmi : Bool) (u : Nat → Choices) :
    ∃ out, Result (ShiftedAvx.Valid b) ShiftedAvx.steps (ShiftedAvx.trace b) b p sp cap m weight factor bmi u log out :=
  correct avxKernel h.layout fits (fun _ lt _ f => avxStage h fits lt f) weight bmi u

/-- Independent address spaces, unused initial contents, BMI settings and
undefined machine choices. Only the normalized factors and weight agree. -/
theorem expansionAgreement {b' p' sp' : W} {m' : Mem} {cap' : Nat}
    (hp : ArrayReady pclmul b p sp cap m) (ha : AvxArray b' p' sp' cap' m')
    (fp : 2^log ≤ cap) (fa : 2^log ≤ cap') (weight : Element) (factor : Nat → Element)
    (bp ba : Bool) (up ua : Nat → Choices) :
    ∃ x y, Result (PclValid b) pclCost (pclTrace b) b p sp cap m weight factor bp up log x ∧
      Result (ShiftedAvx.Valid b') ShiftedAvx.steps (ShiftedAvx.trace b') b' p' sp' cap' m' weight factor ba ua log y ∧
      ∀ j, j < 2^log → Single.loadElement x (Pcl.ptr p j) = Single.loadElement y (Pcl.ptr p' j) := by
  obtain ⟨x,hx⟩ := pclExpansion hp fp weight factor bp up
  obtain ⟨y,hy⟩ := avxExpansion ha fa weight factor ba ua
  exact ⟨x,y,hx,hy,fun j lt => (hx.values j lt).trans (hy.values j lt).symm⟩

end Artifacts.HinokiSelfCheck.Shifted
