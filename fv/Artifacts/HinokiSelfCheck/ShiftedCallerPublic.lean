import Artifacts.HinokiSelfCheck.ShiftedCaller
import Artifacts.HinokiSelfCheck.ShiftedNovelPublic

namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

/-- Includes all six values reloaded by POP. The observer also sees the
pointer and length loads from the output descriptor and basis object. -/
structure SamePublic (q r : Config) (s t : State) : Prop where
  avx : q.avx = r.avx
  base : q.base = r.base
  sp : q.sp = r.sp
  p : q.p = r.p
  inv : q.inv = r.inv
  norm : q.norm = r.norm
  ilen : q.ilen = r.ilen
  nlen : q.nlen = r.nlen
  log : q.log = r.log
  obj : s.reg 7 = t.reg 7
  regs : ∀ l ∈ [3,5,12,13,14,15], s.reg l = t.reg l

private theorem reloads {s t : State} {sp : W} (fit : sp.toNat+144 ≤ 2^64)
    (regs : ∀ l ∈ [3,5,12,13,14,15], s.reg l = t.reg l) (b : W) (a : Nat) :
    End.events b sp a (Stack.saves s sp) = End.events b sp a (Stack.saves t sp) := by
  have same (m : Mem) (i : Nat) (x : W) :
      (Stack.write m sp i x).word (Stack.loc sp i) 8 0 = x := Stack.read_same _ _ _
  unfold End.events End.reload
  simp only [show sp + 72 = Stack.loc sp 72 from rfl,show sp + 80 = Stack.loc sp 80 from rfl,
    show sp + 88 = Stack.loc sp 88 from rfl,show sp + 96 = Stack.loc sp 96 from rfl,
    show sp + 104 = Stack.loc sp 104 from rfl,show sp + 112 = Stack.loc sp 112 from rfl]
  simp (disch := decide) only [Stack.saves,same,Stack.read_other fit,regs]

theorem callerPublic {q r : Config} {s t : State} (h : SamePublic q r s t)
    (fit : q.sp.toNat+144 ≤ 2^64) :
    callerCost q = callerCost r ∧ callerTrace q s = callerTrace r t := by
  obtain ⟨cost,events⟩ := novelPublic h.avx h.base h.sp h.p h.inv h.norm h.log
  constructor
  · rw [callerCost,callerCost,cost]
  · unfold callerTrace beginTrace endTrace callerTables
    rw [events,reloads fit h.regs,h.avx,h.base,h.sp,h.p,h.obj,h.inv,h.norm,h.ilen,h.nlen]

end Artifacts.HinokiSelfCheck.Shifted
