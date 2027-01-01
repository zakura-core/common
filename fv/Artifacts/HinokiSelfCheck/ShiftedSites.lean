import Artifacts.HinokiSelfCheck.ShiftedSiteKernel
import Artifacts.HinokiSelfCheck.ShiftedSiteArgs
import Callers.Hinoki.ScalarSites.Split

/-! From the linked argument moves through CALL, multiplication and RET.
The second BEEP call splits one allocation in half. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.ScalarSites
variable {s : State}

theorem topAvxCall (h : Safe topAvx (topAvxArgs s) s) (equal : s.reg 14 = s.mem.word (s.reg 3+32) 8 0) :
    Executes topAvx (topAvxArgs s) s (topAvxEvents s) :=
  execute h (topAvxInvoke s h.block equal)

theorem packingAvxCall (h : Safe packingAvx (packingAvxArgs s) s) :
    Executes packingAvx (packingAvxArgs s) s (packingAvxEvents s) :=
  execute h (packingAvxInvoke s h.block)

theorem beepAvxCall (h : Safe beepAvx (beepAvxArgs s) s) :
    Executes beepAvx (beepAvxArgs s) s (beepAvxEvents s) :=
  execute h (beepAvxInvoke s h.block)

theorem splitAvxCall (h : Safe splitAvx (splitAvxArgs s) s) (twice : s.reg 0 = s.reg 6 + s.reg 6) :
    Executes splitAvx (splitAvxArgs s) s (splitAvxEvents s) :=
  execute h (splitAvxInvoke s h.block twice)

theorem topPclCall (h : Safe topPcl (topPclArgs s) s) (equal : s.reg 14 = s.mem.word (s.reg 3+32) 8 0) :
    Executes topPcl (topPclArgs s) s (topPclEvents s) :=
  execute h (topPclInvoke s h.block equal)

theorem packingPclCall (h : Safe packingPcl (packingPclArgs s) s) :
    Executes packingPcl (packingPclArgs s) s (packingPclEvents s) :=
  execute h (packingPclInvoke s h.block)

theorem beepPclCall (h : Safe beepPcl (beepPclArgs s) s) (equal : s.reg 5 = s.reg 15) :
    Executes beepPcl (beepPclArgs s) s (beepPclEvents s) :=
  execute h (beepPclInvoke s h.block equal)

theorem splitPclCall (h : Safe splitPcl (splitPclArgs s) s) (twice : s.reg 0 = s.reg 6 + s.reg 6) :
    Executes splitPcl (splitPclArgs s) s (splitPclEvents s) :=
  execute h (splitPclInvoke s h.block twice)

structure Expansion (c : Site) (s : State) (i : Nat) (p : W) : Prop where
  code : Mapped c s p (2^(i+1))
  len : s.reg 6 = BitVec.ofNat 64 (2^i)
  total : s.reg 0 = BitVec.ofNat 64 (2^(i+1))
  buffer : Pcl.BufferOk p (2^(i+1))
  stack : Apart (s.reg 4-32) 32 p (16*2^(i+1))

private theorem reverse {p q : W} {n k : Nat} (h : Apart p n q k) : Apart q k p n := h.symm

private theorem halves {c : Site} {i : Nat} {p : W} (h : Expansion c s i p) :
    Safe c ⟨p,(s.reg 6 <<< (4 : Nat))+p,s.reg 6,s.reg 9 ++ s.reg 8⟩ s ∧
      s.reg 0 = s.reg 6 + s.reg 6 := by
  have a := Callers.Hinoki.ScalarSites.split h.len h.total h.buffer
  have restrict {b : W} {k : Nat} (r : Protected s p (2^(i+1)) b k) :
      Protected s ((s.reg 6 <<< (4 : Nat))+p) (s.reg 6).toNat b k :=
    ⟨r.fits,r.stack,(a.apart r.output).2⟩
  have m := h.code
  exact ⟨⟨⟨m.block,m.low,m.code,restrict m.area,
    m.constant,fun e => restrict (m.data e)⟩,a.src,a.dst,reverse (a.apart h.stack).1,
    reverse (a.apart h.stack).2,a.buffers⟩,a.sum⟩

theorem splitAvxExpansion {i : Nat}
    (h : Expansion splitAvx s i (s.mem.word (s.reg 4+48) 8 0)) :
    Executes splitAvx (splitAvxArgs s) s (splitAvxEvents s) :=
  splitAvxCall (halves h).1 (halves h).2

theorem splitPclExpansion {i : Nat}
    (h : Expansion splitPcl s i (s.mem.word (s.reg 4) 8 0)) :
    Executes splitPcl (splitPclArgs s) s (splitPclEvents s) :=
  splitPclCall (halves h).1 (halves h).2

end Artifacts.HinokiSelfCheck.ShiftedSites
