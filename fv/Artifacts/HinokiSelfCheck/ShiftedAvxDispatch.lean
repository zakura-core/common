import Artifacts.HinokiSelfCheck.ShiftedAvxReturn
import Artifacts.HinokiSelfCheck.ShiftedAvxOdd

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages

structure Valid (b : W) (s : State) : Prop extends MulScalarInto.Valid avx2 b s where
  lo : 24 ≤ (s.reg 4).toNat
  hi : (s.reg 4).toNat + 8 ≤ 2^64
  buffers : Pcl.Room avx2 b (s.reg 7) (s.reg 2) (s.reg 6).toNat
  input : Apart (s.reg 7) (16*(s.reg 6).toNat) (s.reg 4 - 24) 24
  output : Apart (s.reg 2) (16*(s.reg 6).toNat) (s.reg 4 - 24) 32
  constant : s.mem.word (residuePtr b) 8 0 = 0x87
  fits : (residuePtr b).toNat + 8 ≤ 2^64
  stable : Apart (residuePtr b) 8 (s.reg 4 - 24) 24
  readonly : Apart (residuePtr b) 8 (s.reg 2) (16*(s.reg 6).toNat)

structure Dispatch (b : W) (s t : State) : Prop where
  pc : t.rip = if (s.reg 6).toNat < 2 then b+98 else b+29
  stack : t.reg 4 = s.reg 4 - 24
  image : avx2.In b t.mem
  frame : ∀ a, ¬ Within a (s.reg 4 - 24) 24 → t.mem a = s.mem a
  kept : ∀ r : Loc, r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

private theorem select : Threshold.Selects avx2 23 6 2 98 29 := by
  apply Threshold.select (k := 1) (disp := 69) (be := true) rfl
    (by decide +kernel) (by decide +kernel)
  intro b n
  simp only [Threshold.be, BitVec.add_assoc]
  split <;> first | rfl | (split <;> first | rfl | omega)

variable {s t : State} {b : W}

theorem enter (h : Valid b s) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 7 u s = some (t,MulScalarInto.trace b (s.reg 4) ++ Threshold.events b 23) ∧
      Dispatch b s t := by
  obtain ⟨v,run,p⟩ := ShiftedEntry.avx h.toValid bmi u
  obtain ⟨z,branch,q,m,k⟩ := select bmi b v (fun i => u (i+5)) p.image p.pc
  refine ⟨z,Scan.append run branch,?_,(k 4 (by decide)).trans p.stack,
    by rw [m]; exact p.image,?_,?_⟩
  · rw [q,p.kept 6 (by decide)]
    split <;> rfl
  · intro a out
    have stack := h.lo
    rw [m,p.memory, SliceGuard.saved, SliceGuard.write_out, SliceGuard.write_out]
    all_goals try unfold Within
    all_goals unfold Within at out
    all_goals simp only [BitVec.toNat_add,BitVec.toNat_sub,show (8 : W).toNat = 8 by rfl,
      show (24 : W).toNat = 24 by rfl, show (16 : W).toNat = 16 by rfl] at *
    all_goals omega
  · intro r hr
    exact (k r (fun e => hr (List.mem_cons_of_mem _ e))).trans (p.kept r hr)

theorem constantRead (h : Valid b s) (r : Dispatch b s t) :
    t.mem.word (residuePtr b) 8 0 = 0x87 := by
  refine Eq.trans ?_ h.constant
  apply Abi.word_congr
  intro j hj _
  apply r.frame
  have fit := h.fits
  have sep := h.stable
  unfold Apart at sep
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def path (b src dst : W) (n : Nat) :=
  if n < 2 then shortEvents b src dst n
  else events b src dst n ++ oddEvents b src dst n

def pathCost (n : Nat) :=
  if n < 2 then (if n = 0 then 2 else 24)
  else cost n + (if Wide.done n < n then 17 else 2)

private theorem shortLength (b src dst : W) (n : Nat) :
    (shortEvents b src dst n).length = if n = 0 then 2 else 24 := by
  unfold shortEvents
  split <;> rfl

private theorem oddLength (b src dst : W) (n : Nat) :
    (oddEvents b src dst n).length = if Wide.done n < n then 17 else 2 := by
  unfold oddEvents
  split <;> rfl

theorem dispatch (hm : avx2.In b s.mem)
    (pc : s.rip = if (s.reg 6).toNat < 2 then b+98 else b+29)
    (room : Pcl.Room avx2 b (s.reg 7) (s.reg 2) (s.reg 6).toNat)
    (poly : s.mem.word (residuePtr b) 8 0 = 0x87)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (pathCost (s.reg 6).toNat) u s =
      some (t,path b (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧
      t.rip = (if (s.reg 6).toNat = 1 then b+215 else b+579) ∧
      Wide.Prefix s (s.reg 6).toNat t.mem ∧ Wide.Fixed s t := by
  unfold pathCost path
  by_cases small : (s.reg 6).toNat < 2
  · rw [ite_eq_left small] at pc
    rw [ite_eq_left small,ite_eq_left small]
    obtain ⟨t,run,q,m,k⟩ := short hm pc room small bmi u
    rw [shortLength] at run
    refine ⟨t,run,?_,m,k⟩
    rw [q]; split <;> split <;> first | omega | rfl
  · rw [ite_eq_right small] at pc
    rw [ite_eq_right small,ite_eq_right small]
    obtain ⟨v,run,p⟩ := body hm pc room poly bmi u
    obtain ⟨t,tail,q,m,k⟩ := odd room p.image p.pc p.index p.written p.fixed p.scalar
      bmi (fun j => u (j+cost (s.reg 6).toNat))
    rw [oddLength] at tail
    exact ⟨t,Scan.append run tail,by rw [ite_eq_right (by omega)]; exact q,m,k⟩

end Artifacts.HinokiSelfCheck.ShiftedAvx
