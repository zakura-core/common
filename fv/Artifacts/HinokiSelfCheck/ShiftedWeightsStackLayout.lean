import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Callers.Hinoki.BinaryWeights.Stack

namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.BinaryWeights

theorem stackAvx : Stack.Layout weightsAvx := by constructor <;> decide +kernel
theorem stackPcl : Stack.Layout weightsPcl := by constructor <;> decide +kernel

end Artifacts.HinokiSelfCheck.Shifted.Weights
