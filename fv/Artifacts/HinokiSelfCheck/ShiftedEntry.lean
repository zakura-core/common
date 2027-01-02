import Artifacts.HinokiSelfCheck.ShiftedImages
import Kernels.BinaryField.X86.MulScalarInto

namespace Artifacts.HinokiSelfCheck.ShiftedEntry
open Isa Isa.Core Machine Kernels.BinaryField.X86
open ShiftedImages

theorem avxLayout : MulScalarInto.Layout avx2 0x234 := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

theorem pclLayout : MulScalarInto.Layout pclmul 0xa4 := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

theorem avx {b : W} {s : State} (h : MulScalarInto.Valid avx2 b s) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 5 u s = some (t, MulScalarInto.trace b (s.reg 4)) ∧
      MulScalarInto.Post avx2 b s t :=
  MulScalarInto.enter avxLayout h bmi u

theorem pcl {b : W} {s : State} (h : MulScalarInto.Valid pclmul b s) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 5 u s = some (t, MulScalarInto.trace b (s.reg 4)) ∧
      MulScalarInto.Post pclmul b s t :=
  MulScalarInto.enter pclLayout h bmi u

end Artifacts.HinokiSelfCheck.ShiftedEntry
