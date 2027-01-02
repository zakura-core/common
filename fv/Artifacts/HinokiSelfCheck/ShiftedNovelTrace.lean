import Artifacts.HinokiSelfCheck.ShiftedNovelReady
import Callers.Hinoki.NovelBasis.LinkedTail

namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

def factorEvents (q : Config) (i : Nat) :=
  if q.avx then Factor.avxPre q.base q.sp (Pcl.ptr q.inv i)
  else Factor.pclPre q.base q.sp (Pcl.ptr q.inv i) q.inv

def updateEvents (q : Config) (i : Nat) :=
  if q.avx then Factor.avxPost q.base q.sp (Pcl.ptr q.norm i)
  else Factor.pclPost q.base q.sp (Pcl.ptr q.norm i)

def kernelEvents (q : Config) (i : Nat) :=
  (if q.avx then ShiftedAvx.trace else pclTrace) (novelTarget q) (q.sp-8) q.p (Pcl.ptr q.p (2^i)) (2^i)

def kernelCost (q : Config) (i : Nat) :=
  (if q.avx then ShiftedAvx.steps else pclCost) (2^i)

def preEvents (q : Config) (i : Nat) :=
  (guardTrace q.avx q.base q.sp ++ factorEvents q i) ++ argTrace q

def preCost (q : Config) := (12 + (if q.avx then 24 else 29)) + 7

def postEvents (q : Config) (i : Nat) :=
  (normTrace q ++ updateEvents q i) ++ backTrace q

def postCost (q : Config) := (normCost q + (if q.avx then 22 else 26)) + backCost q

def stageEvents (q : Config) (i : Nat) :=
  (preEvents q i ++ kernelEvents q i) ++ postEvents q i

def stageCost (q : Config) (i : Nat) := preCost q + kernelCost q i + postCost q

def loopEvents (q : Config) (i : Nat) : Nat → List Event
  | 0 => []
  | k+1 => stageEvents q i ++ loopEvents q (i+1) k

def loopCost (q : Config) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => stageCost q i + loopCost q (i+1) k

def novelTrace (q : Config) := loopEvents q 0 q.log
def novelCost (q : Config) := loopCost q 0 q.log

end Artifacts.HinokiSelfCheck.Shifted
