import Artifacts.HinokiSelfCheck.ShiftedWeightsLayout
import Artifacts.HinokiSelfCheck.ShiftedWeightsKernel
import Callers.Hinoki.BinaryWeights.Invoke
import Callers.Hinoki.BinaryWeights.Advance

/-! The successful loop from +96 through the last JNE. Its event sequence
uses only public addresses, lengths, and the starting row and cursor. -/
namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.BinaryWeights

def stageCost (q : Config) (bit len : Nat) := 36 + kernelCost q bit len + 4
def stageEvents (q : Config) (bit len dst : Nat) :=
  (args q bit dst ++ kernelEvents q bit len dst) ++ tail q

private def cost (q : Config) (bit len : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := q.count bit len
    stageCost q bit len + if k = len then 0 else cost q (bit+k) (len-k) n

private def events (q : Config) (bit len dst : Nat) : Nat → List Event
  | 0 => []
  | n+1 =>
    let k := q.count bit len
    stageEvents q bit len dst ++
      if k = len then [] else events q (bit+k) (len-k) (dst+k) n

def loopCost (q : Config) (bit len _dst : Nat) := cost q bit len len
def loopEvents (q : Config) (bit len dst : Nat) := events q bit len dst len

variable {q : Config} {bit len dst : Nat} {s z t : State}

theorem stage (h : Fixed q) (b : Bounds q bit len dst) (ld : Loaded q s.mem)
    (hd : Head q bit len s) (hdr : Header q s.mem) (data : Inputs q s.mem)
    (ptr : s.mem.word q.dst 8 0 = word dst)
    (ro : ReadOnly q q.base (image q).bytes.length) (hm : (image q).In q.base s.mem)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (stageCost q bit len) u s = some (t,stageEvents q bit len dst) ∧
      More q bit len dst s t := by
  obtain ⟨v,r1,k⟩ := invoke (layout q) h b hd hdr data ptr hm bmi u
  change Scan.run bmi 36 u s = some (v,args q bit dst) at r1
  obtain ⟨w,r2,r⟩ := kernel h b ld k bmi (fun j => u (j+36))
  obtain ⟨t,r3,p⟩ := advanceRun (layout q) h b hd ptr r ro hm bmi
    (fun j => u (j+(36+kernelCost q bit len)))
  exact ⟨t, Scan.append (Scan.append r1 r2) r3, p⟩

private theorem join (h : Fixed q) (b : Bounds q bit len dst)
    (a : More q bit len dst s t) (go : q.count bit len ≠ len)
    (zpost : LoopPost q (bit+q.count bit len) (len-q.count bit len) (dst+q.count bit len) t z) :
    LoopPost q bit len dst s z := by
  let k := q.count bit len
  have pos : 0 < k := b.progress
  have le : k ≤ len := Nat.min_le_right _ _
  have rest : 0 < len-k := by change k ≠ len at go; omega
  have fits : dst+k+(len-k) ≤ q.cap := by have := b.slots; omega
  refine ⟨zpost.pc,zpost.stack,zpost.mx.trans a.mx,?_,?_,?_⟩
  · rw [zpost.dstNow,show dst+q.count bit len+(len-q.count bit len) = dst+len from
      (show dst+k+(len-k) = dst+len by omega)]
  · intro j hj
    by_cases lt : j < k
    · exact (zpost.frame.before h fits lt rest).trans (a.result j lt)
    · have eq := zpost.result (j-k) (show j-k < len-k by omega)
      have col : q.col (bit+j) < q.ncols := by
        rw [Config.col,Nat.div_lt_iff_lt_mul (show 0 < q.nrows from Nat.two_pow_pos _),
          Nat.mul_comm q.ncols]
        have := b.cols; omega
      have st := a.frame.stable h (chunkBounds b)
      rw [show dst+q.count bit len+(j-k) = dst+j from (show dst+k+(j-k) = dst+j by omega),
          show bit+q.count bit len+(j-k) = bit+j from (show bit+k+(j-k) = bit+j by omega)] at eq
      exact eq.trans (st.product h col)
  · have f := a.frame.join zpost.frame h fits pos rest
    rwa [show q.count bit len + (len - q.count bit len) = len from Nat.add_sub_of_le le] at f

private theorem iter (fuel : Nat) (h : Fixed q) (b : Bounds q bit len dst)
    (enough : len ≤ fuel) (ld : Loaded q s.mem)
    (hd : Head q bit len s) (hdr : Header q s.mem) (data : Inputs q s.mem)
    (ptr : s.mem.word q.dst 8 0 = word dst)
    (ro : ReadOnly q q.base (image q).bytes.length) (hm : (image q).In q.base s.mem)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (cost q bit len fuel) u s = some (z,events q bit len dst fuel) ∧
      LoopPost q bit len dst s z := by
  induction fuel generalizing s bit len dst u with
  | zero => have := b.positive; omega
  | succ n ih =>
    obtain ⟨t,run,a⟩ := stage h b ld hd hdr data ptr ro hm bmi u
    rw [cost,events]
    by_cases stop : q.count bit len = len
    · simp only [stop,ite_true,Nat.add_zero,List.append_nil]
      exact ⟨t,run,a.stop stop,a.stack,a.mx,by rw [a.dstNow,stop],
        by simpa only [stop] using a.result,by simpa only [stop] using a.frame⟩
    · simp only [ite_eq_right stop]
      have st := a.frame.stable h (chunkBounds b)
      have pos := b.progress
      have le : q.count bit len ≤ len := Nat.min_le_right _ _
      have next : Bounds q (bit+q.count bit len) (len-q.count bit len) (dst+q.count bit len) := by
        have := b.fits; have := b.cols; have := b.slots
        constructor <;> omega
      obtain ⟨z,r,p⟩ := ih next (by omega) (ld.move st) (a.go stop)
        (st.header h hdr) (st.inputs h data) a.dstNow (st.image ro hm)
        (fun j => u (j+stageCost q bit len))
      exact ⟨z,Scan.append run r,join h b a stop p⟩

theorem loop (h : Fixed q) (b : Bounds q bit len dst) (ld : Loaded q s.mem)
    (hd : Head q bit len s) (hdr : Header q s.mem) (data : Inputs q s.mem)
    (ptr : s.mem.word q.dst 8 0 = word dst)
    (ro : ReadOnly q q.base (image q).bytes.length) (hm : (image q).In q.base s.mem)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (loopCost q bit len dst) u s = some (z,loopEvents q bit len dst) ∧
      LoopPost q bit len dst s z :=
  iter len h b (Nat.le_refl _) ld hd hdr data ptr ro hm bmi u

end Artifacts.HinokiSelfCheck.Shifted.Weights
