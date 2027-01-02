import Artifacts.HinokiSelfCheck.ShiftedCallerLayout
import Artifacts.HinokiSelfCheck.ShiftedCallerReady
import Callers.Hinoki.NovelBasis.StartPrefix

/-! Entry at scaled_at_into, including the initial weight store, the two
panic guards and loads of table pointers and lengths. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis
open Callers.Hinoki.NovelBasis.Linked

theorem callerLayout (q : Config) : Start.Layout (novelImage q) q.avx := by
  unfold novelImage
  cases q.avx
  · exact callerPcl
  · exact callerAvx

def beginTrace (q : Config) (obj : W) :=
  (Start.prefixEvents q.base q.sp q.p ++
    Start.metaTrace q.base q.sp obj (callerTables q) q.avx) ++ Start.initTrace q.base q.sp

theorem callerStart {q : Config} {s : State} (h : CallerReady q s) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 28 u s = some (z,beginTrace q (s.reg 7)) ∧
      Context q 0 z ∧ z.mem = q.initial := by
  have d := callerLayout q
  have ne : (Stack.saves s q.sp).word (q.sp+136) 8 0 ≠ 0 := by
    have pos : 0 < q.cap := Nat.two_pow_pos _
    have fit := h.array.fits
    rw [h.savedLen,Ne,BitVec.toNat_eq,BitVec.toNat_ofNat,show (0 : W).toNat = 0 by rfl]
    omega
  obtain ⟨v,first,a⟩ := Start.prefixRun d h.room h.seedRoom h.image h.pc h.stack ne h.savedOut bmi u
  have pc : v.rip = q.base+56 := by
    have nz : s.reg 6 ≠ 0 := by
      have pos := h.positive
      have bound := h.small
      rw [h.log,Ne,BitVec.toNat_eq,BitVec.toNat_ofNat,show (0 : W).toNat = 0 by rfl]
      omega
    rw [a.pc,ite_eq_right nz]
    exact BitVec.add_zero _
  have data : Start.Reads (callerTables q) v.mem (s.reg 7) := by rw [a.mem]; exact h.seedReads
  obtain ⟨w,mid,c⟩ := Start.loadMeta d h.room a.image pc a.stack a.arg data h.objFit
    (by have sep := h.objStack; unfold Apart at *; omega) bmi (fun i => u (i+15))
  obtain ⟨z,last,e⟩ := Start.initRun d h.room c.image c.pc c.stack h.align bmi (fun i => u (i+22))
  refine ⟨z,Scan.append (Scan.append first mid) last,⟨⟨?_,?_,e.id,e.offset,?_,?_,?_⟩,e.pc,?_,e.residue⟩,?_⟩
  · exact (e.kept 4 (by simp)).trans c.stack
  · exact (e.kept (Start.limit q.avx) (by simp)).trans (c.lim.trans (a.lim.trans h.log))
  · exact (e.kept 14 (by simp)).trans c.norm
  · exact (e.kept 3 (by simp)).trans c.table
  · exact (e.kept Loc.mxcsr (by simp)).trans (c.mx.trans (a.mx.trans h.mx))
  · change z.reg (Start.high q.avx) ++ z.reg 2 = q.point
    rw [e.kept _ (by simp),e.kept 2 (by simp),c.hi,c.lo,a.hi,a.lo,h.point]
  · rw [e.mem,c.mem,a.mem,h.initial]
    rfl
end Artifacts.HinokiSelfCheck.Shifted
