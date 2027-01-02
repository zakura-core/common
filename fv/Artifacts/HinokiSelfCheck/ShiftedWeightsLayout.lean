import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Callers.Hinoki.BinaryWeights.Layout

namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open Isa Callers.Hinoki.BinaryWeights

def image (q : Config) := if q.avx then weightsAvx else weightsPcl

theorem layoutAvx : Layout weightsAvx true (weightsOffset true) := by constructor <;> decide +kernel
theorem layoutPcl : Layout weightsPcl false (weightsOffset false) := by constructor <;> decide +kernel
theorem layout (q : Config) : Layout (image q) q.avx (weightsOffset q.avx) := by
  unfold image
  cases q.avx
  · exact layoutPcl
  · exact layoutAvx

end Artifacts.HinokiSelfCheck.Shifted.Weights
