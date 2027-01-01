import Artifacts.HinokiSelfCheck.ShiftedNovelTrace

/-! Neither table contents nor the point, weight, and arbitrary initial
registers determine the event list. The guard bounds on the two table
lengths are enough, so the lengths themselves may also differ. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked


theorem novelPublic {q r : Config} (avx : q.avx = r.avx) (base : q.base = r.base)
    (sp : q.sp = r.sp) (p : q.p = r.p) (inv : q.inv = r.inv)
    (norm : q.norm = r.norm) (log : q.log = r.log) :
    novelCost q = novelCost r ∧ novelTrace q = novelTrace r := by
  have eq (k i : Nat) :
      loopCost q i k = loopCost r i k ∧ loopEvents q i k = loopEvents r i k := by
    induction k generalizing i with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨count,events⟩ := ih (i+1)
      rw [loopCost,loopCost,loopEvents,loopEvents,count,events]
      constructor
      · simp only [stageCost,preCost,kernelCost,postCost,normCost,backCost,avx]
      · simp only [stageEvents,preEvents,factorEvents,argTrace,kernelEvents,novelTarget,
          postEvents,normTrace,updateEvents,backTrace,avx,base,sp,p,inv,norm]
  unfold novelCost novelTrace
  rw [log]
  exact eq r.log 0

end Artifacts.HinokiSelfCheck.Shifted
