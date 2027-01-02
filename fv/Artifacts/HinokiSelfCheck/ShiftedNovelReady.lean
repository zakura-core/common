import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Artifacts.HinokiSelfCheck.ShiftedStages
import Callers.Hinoki.NovelBasis.Linked

namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis.Linked

def novelTarget (q : Config) := q.base + novelOffset q.avx

def novelImage (q : Config) := if q.avx then novelAvx else novelPcl

structure NovelReady (q : Config) : Prop extends Safe (novelImage q) q where
  avx : q.avx = true → AvxArray (novelTarget q) q.p (q.sp-8) q.cap q.initial
  pcl : q.avx = false → ArrayReady pclmul (novelTarget q) q.p (q.sp-8) q.cap q.initial
  callee : Apart (novelTarget q) (if q.avx then avx2 else pclmul).bytes.length (q.sp-32) 96
  constant : q.avx = true → Apart (ShiftedAvx.residuePtr (novelTarget q)) 8 (q.sp-32) 96

end Artifacts.HinokiSelfCheck.Shifted
