import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Callers.Hinoki.NovelBasis.LinkedLayout

namespace Artifacts.HinokiSelfCheck.Shifted
open Callers.Hinoki.NovelBasis.Linked

theorem guardAvx : Guard novelAvx true := by constructor <;> decide +kernel
theorem guardPcl : Guard novelPcl false := by constructor <;> decide +kernel
theorem argsAvx : Args novelAvx true (novelOffset true) := by constructor <;> decide +kernel
theorem argsPcl : Args novelPcl false (novelOffset false) := by constructor <;> decide +kernel
theorem tailAvx : AvxTail novelAvx := by constructor <;> decide +kernel
theorem tailPcl : PclTail novelPcl := by constructor <;> decide +kernel

end Artifacts.HinokiSelfCheck.Shifted
