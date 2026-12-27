import Hinoki.InitLoop
import Spec.ProverRow

/-! Compose the inlined prover row, the direct kernel call and the
external copy. The initial contents of the output are unconstrained. -/
namespace Hinoki.BuildRow
open Isa Isa.Core Machine Caller AccumulateShifted

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def inputs (s : State) : Spec.TracePacking.Inputs :=
  ⟨view s.mem (s.reg 15), InitSetup.mask s, InitSetup.hi s ++ InitSetup.lo s,
    view s.mem (weights s), view s.mem (inputSlices s)⟩

variable {base target : W} {scratch : Nat} {s t w : State}

private theorem Frame.read {q : W} (f : Frame s t) (fit : q.toNat + 8 ≤ 2^64)
    (apart : Apart q 8 (values s) 2048) : t.mem.word q 8 0 = s.mem.word q 8 0 := by
  apply Abi.word_congr
  intro j hj _
  apply f
  unfold Apart at apart
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem weights_eq (h : Valid base target scratch s) (v : Invariant base s t 128) :
    weights t = weights s := by
  have bound := h.claim
  have sep := h.claimOut
  unfold Apart at sep
  rw [weights, weights, v.claim]
  apply v.frame.read
  all_goals try unfold Apart
  all_goals rw [BitVec.toNat_add, show (0x30 : W).toNat = 48 by rfl]; omega

private theorem table_eq (h : Valid base target scratch s) (f : Frame s t) :
    Basis.snapshot (basis base) t.mem = Basis.image := by
  apply Basis.mapped_iff.mpr
  intro i hi
  rw [← Basis.mapped_iff.mp h.table i hi, Mem.bytes, Mem.bytes]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [Abi.add_ofNat]
  apply f
  have fit := h.tableFit
  have sep := h.tableOut
  unfold Apart at sep
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

/-- Derive every premise of the four-instruction caller segment from the
entry layout and the state produced by the loop. -/
theorem ready (h : Valid base target scratch s) (v : Invariant base s t 128) :
    ReduceCall.Valid base target scratch t := by
  have bound := h.upper
  have sep := h.codeOut
  unfold Apart at sep
  have caller : Caller.image.In (site base) t.mem := by
    apply v.frame.code h.caller
    · change (site base).toNat + 20 ≤ _
      rw [site, BitVec.toNat_add, show (0x322 : W).toNat = 0x322 by rfl]; omega
    · change Apart (site base) 20 _ _
      rw [Apart, site, BitVec.toNat_add, show (0x322 : W).toNat = 0x322 by rfl]; omega
  have kernel : Kernel.image.In base t.mem := by
    apply v.frame.code h.kernel
    · change base.toNat + 372 ≤ _; omega
    · change Apart base 372 _ _
      unfold Apart; omega
  have resolved := (v.frame.read (q := Call.slot base)
    (by rw [Call.slot, BitVec.toNat_add, show (0x889c0 : W).toNat = 0x889c0 by rfl]; omega)
    h.gotOut).trans h.resolved
  have pc : t.rip = site base := by
    rw [v.pc, InitNext.atIndex, ite_eq_left rfl, ReducePrefix.entry, BitVec.add_assoc]; rfl
  have out : values t = values s := by rw [values,v.sp]; rfl
  have stack : ReduceCall.bottom t scratch = ReduceCall.bottom s scratch := by
    rw [ReduceCall.bottom,v.sp]; rfl
  have src : inputSlices t = inputSlices s := v.slices
  refine ⟨pc,caller,kernel,table_eq h v.frame,h.lower,h.aligned,h.upper,resolved,
    h.nonnull,?_,h.push,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [out,stack,src,v.sp,weights_eq h v]
  · exact h.stack
  · exact h.abi
  · exact h.locals
  · exact h.input
  · exact h.slices
  · exact h.sliceAlign
  · exact h.codeStack
  · exact h.tableStack
  · exact h.gotStack
  · exact h.weightsStack
  · exact h.slicesStack
  · exact h.codeOut
  · exact h.tableOut
  · exact h.gotOut
  · exact h.weightsOut
  · exact h.slicesOut

structure Result (base : W) (scratch : Nat) (s w : State) : Prop where
  pc : w.rip = continuation base
  sp : w.reg 4 = s.reg 4
  claim : w.reg 5 = s.reg 5
  slices : w.reg 14 = s.reg 14
  seeds : w.reg 15 = s.reg 15
  output : view w.mem (values s) = Spec.TracePacking.proverRow (inputs s)
  table : Basis.snapshot (basis base) w.mem = Basis.image
  frame : ∀ x, ¬ Within x (ReduceCall.bottom s scratch) (scratch+2096) →
    ¬ Within x (values s) 2048 → w.mem x = s.mem x

private theorem finish (h : Valid base target scratch s) (v : Invariant base s t 128)
    (r : ReduceCall.Result base scratch t w) : Result base scratch s w := by
  have out : values t = values s := by rw [values,v.sp]; rfl
  have stack : ReduceCall.bottom t scratch = ReduceCall.bottom s scratch := by
    rw [ReduceCall.bottom,v.sp]; rfl
  refine ⟨?_,r.sp.trans v.sp,(r.saved 5 (by decide)).trans v.claim,
    (r.saved 14 (by decide)).trans v.slices,(r.saved 15 (by decide)).trans v.seeds,
    ?_,r.table,?_⟩
  · rw [r.pc,continuation,ReducePrefix.entry, BitVec.add_assoc]; rfl
  · have init : view t.mem (values s) = initial s := funext fun i => v.done i i.isLt
    have src : inputSlices t = inputSlices s := v.slices
    have eq := r.output
    rw [out,init,weights_eq h v,src,v.frame.row h.input (by decide) h.weightsOut,
        v.frame.row h.slices (by decide) h.slicesOut] at eq
    exact eq
  · intro x a b
    exact (r.frame x (by rw [stack]; exact a) (by rw [out]; exact b)).trans (v.frame x b)

def before (base target : W) (s t a : State) :=
  events base s 128 ++ (Caller.events base t ++ Entry.beforeEvents base target a)

def steps := 14 + 128 * 51

theorem correct (bmi1 : Bool) (h : Valid base target scratch s) (u : Choices) :
    ∃ t a c, Scan.run bmi1 (steps+15) u s = some (c, before base target s t a) ∧
      Invariant base s t 128 ∧ Caller.Post base t a ∧ LinkedBasis.Valid base target scratch a ∧
      Libc.Args target scratch c ∧ (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ z, Scan.run bmi1 (5 + (body base a).length + 7) u' w =
          some (z, afterEvents base a w) ∧ Result base scratch s z := by
  obtain ⟨t,init,v⟩ := initializeRow bmi1 h u 128 (by decide)
  obtain ⟨a,c,run,call,valid,args,possible,tail⟩ :=
    ReduceCall.correct bmi1 (ready h v) (fun j => u (j+steps))
  refine ⟨t,a,c,Scan.append init run,v,call,valid,args,possible,?_⟩
  intro w ret u'
  obtain ⟨z,after,result⟩ := tail w ret u'
  exact ⟨z,after,finish h v result⟩

end Hinoki.BuildRow
