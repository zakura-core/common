import Artifacts.HinokiSelfCheck.ShiftedAvxDispatch

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

structure Returned (s z : State) : Prop where
  pc : z.rip = s.mem.word (s.reg 4) 8 0
  sp : z.reg 4 = s.reg 4 + 8
  kept : ∀ r : Loc, Wide.Protected r → r ≠ 4 → z.reg r = s.reg r
  result : ∀ j, j < (s.reg 6).toNat →
    Single.loadElement z.mem (Pcl.ptr (s.reg 2) j) =
      Spec.F128.mul (Single.loadElement s.mem (Pcl.ptr (s.reg 7) j)) (s.reg 9 ++ s.reg 8)
  frame : ∀ a, ¬ Within a (s.reg 4 - 24) 24 →
    ¬ Within a (s.reg 2) (16*(s.reg 6).toNat) → z.mem a = s.mem a

def trace (b sp src dst : W) (n : Nat) :=
  ((MulScalarInto.trace b sp ++ Threshold.events b 23) ++ path b src dst n) ++ exitTrace b sp n

def steps (n : Nat) := 7 + pathCost n + (if n = 1 then 2 else 3)

private theorem exitLength (b sp : W) (n : Nat) :
    (exitTrace b sp n).length = if n = 1 then 2 else 3 := by
  unfold exitTrace
  split <;> rfl

variable {b : W} {s : State}

/-- Entry through RET for every legal length, with a trace determined by
the code address, stack pointer, buffer addresses and element count. -/
theorem All (h : Valid b s) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (steps (s.reg 6).toNat) u s =
      some (z,trace b (s.reg 4) (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧ Returned s z := by
  obtain ⟨v,entry,r⟩ := enter h bmi u
  have src := r.kept 7 (by decide)
  have dst := r.kept 2 (by decide)
  have len := r.kept 6 (by decide)
  have room : Pcl.Room avx2 b (v.reg 7) (v.reg 2) (v.reg 6).toNat := by
    rw [src,dst,len]; exact h.buffers
  obtain ⟨w,work,p,mem,fixed⟩ := dispatch r.image (by rw [len]; exact r.pc) room
    (constantRead h r) bmi (fun i => u (i+7))
  rw [src,dst,len] at work
  rw [len] at p
  obtain ⟨z,done,pc,sp,m,k⟩ := leave (mapped mem ⟨r.image,room⟩) p bmi
    (fun i => u (i+(7+pathCost (s.reg 6).toNat)))
  have stack : w.reg 4+24 = s.reg 4 := by
    rw [fixed 4 (by decide),r.stack,BitVec.sub_add_cancel]
  rw [stack,exitLength] at done
  rw [stack] at pc sp
  have frame (a : W) (hs : ¬ Within a (s.reg 4 - 24) 24)
      (hd : ¬ Within a (s.reg 2) (16*(s.reg 6).toNat)) : w.mem a = s.mem a :=
    (mem.frame a (by rw [dst,len]; exact hd)).trans (r.frame a hs)
  refine ⟨z,Scan.append (Scan.append entry work) done,?_,sp,?_,?_,by rw [m]; exact frame⟩
  · rw [pc]
    apply Abi.word_congr
    intro j hj _
    have sep := h.output
    have lo := h.lo
    have hi := h.hi
    unfold Apart at sep
    rw [BitVec.toNat_sub,show (24 : W).toNat = 24 by rfl] at sep
    apply frame
    all_goals simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_sub,
      show (24 : W).toNat = 24 by rfl]
    all_goals omega
  · intro l hl ne
    rw [k l hl ne,fixed l hl,r.kept l]
    simp only [Wide.Protected,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e|e|e|e|e|e|e|e|e|e|e <;> subst l <;> first | decide | contradiction
  · intro j hj
    have e := mem.result j (by rw [len]; exact hj)
    rw [src,dst,r.kept 9 (by decide),r.kept 8 (by decide)] at e
    rw [m,e]
    have same : Single.loadElement v.mem (Pcl.ptr (s.reg 7) j) =
        Single.loadElement s.mem (Pcl.ptr (s.reg 7) j) := by
      apply Pcl.load_eq (h.buffers.input.limit hj)
      intro a ha
      apply r.frame
      have sep := h.input
      have inside := h.buffers.input.inside hj ha
      unfold Apart at sep
      unfold Within at inside ⊢
      omega
    rw [same]

/-- The linked RIP-relative broadcast reads the named polynomial word. -/
theorem linkedResidue : residuePtr avx2PC = ShiftedImages.residue := by decide +kernel

/-- The frame preserves every input byte for separate slices. -/
theorem unchanged {z : State} (h : Valid b s) (out : Returned s z)
    (apart : Apart (s.reg 7) (16*(s.reg 6).toNat) (s.reg 2) (16*(s.reg 6).toNat))
    (a : W) (ha : Within a (s.reg 7) (16*(s.reg 6).toNat)) : z.mem a = s.mem a := by
  have sep := h.input
  unfold Apart at sep apart
  unfold Within at ha
  apply out.frame <;> unfold Within <;> omega

end Artifacts.HinokiSelfCheck.ShiftedAvx
