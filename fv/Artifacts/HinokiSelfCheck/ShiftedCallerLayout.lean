import Callers.Hinoki.NovelBasis.Start
import Artifacts.HinokiSelfCheck.ShiftedCallerImages

namespace Artifacts.HinokiSelfCheck.Shifted
open Callers.Hinoki.NovelBasis

theorem callerAvx : Start.Layout novelAvx true := by
  constructor <;> first | decide +kernel | constructor <;> decide +kernel
theorem callerPcl : Start.Layout novelPcl false := by
  constructor <;> first | decide +kernel | constructor <;> decide +kernel
end Artifacts.HinokiSelfCheck.Shifted
