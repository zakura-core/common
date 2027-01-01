import Artifacts.HinokiSelfCheck.ShiftedEntry
import Kernels.BinaryField.X86.ShiftedPclLoop

/-! Trace of the linked PCLMUL-only wrapper from the first length
spill through the empty and nonempty paths to RET. -/
namespace Artifacts.HinokiSelfCheck.ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86.MulScalarInto
open ShiftedImages

def Kept (s t : State) := ∀ r : Loc, r ∉ [Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

/-- Both builds write the two length slots in their new stack frame.
The input, destination, scalar and all callee-saved registers survive. -/
structure Ready (I : Image) (b : W) (s t : State) : Prop where
  stack : t.reg 4 = s.reg 4 - 24
  memory : t.mem = SliceGuard.saved s.mem (s.reg 4 - 24) (s.reg 6)
  image : I.In b t.mem
  kept : ∀ r : Loc, r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

private theorem preserve {s t v : State} {b : W} {I : Image}
    (p : Ready I b s t) (m : v.mem = t.mem) (k : Kept t v) : Ready I b s v := by
  refine ⟨(k 4 (by decide)).trans p.stack,m.trans p.memory,by rw [m]; exact p.image,?_⟩
  intro r hr
  exact (k r (fun h => hr (List.mem_cons_of_mem _ h))).trans (p.kept r hr)

theorem pclDispatch {b : W} {s : State} (h : Valid pclmul b s) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 7 u s = some (t,trace b (s.reg 4) ++ [quiet (b+23),quiet (b+26)]) ∧ Ready pclmul b s t ∧
      t.rip = b + (if s.reg 6 = 0 then 182 else 32) := by
  obtain ⟨v,run,p⟩ := ShiftedEntry.pcl h bmi u
  obtain ⟨t,tail,pc,m,k⟩ := zeroCheck (a := 23) (n := 6) (d := 150) rfl
    (by decide +kernel) (by decide +kernel) p.image p.pc bmi (fun i => u (i+5))
  rw [p.pc] at tail
  refine ⟨t,Scan.append run tail,preserve ⟨p.stack,p.memory,p.image,p.kept⟩ m k,?_⟩
  rw [pc,p.kept 6 (by decide),BitVec.add_assoc]
  split <;> rfl

private def release :=
  let v := E.add (.reg 4) (.c 24)
  (4, v) :: X86.addFlags 64 (.reg 4) (.c 24) (.c 0) v

private def ret : Micro :=
  { acc := some { addr := .reg 4, size := 8, load := true },
    sets := [(4, .add (.reg 4) (.c 8))], next := .jump (.m 0) }

def exitTrace (p sp : W) : List Event := [quiet p,⟨p+4,sp,8,false,[]⟩]

structure Returned (s z : State) : Prop where
  pc : z.rip = s.mem.word (s.reg 4) 8 0
  sp : z.reg 4 = s.reg 4 + 8
  kept : ∀ r : Loc, r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → z.reg r = s.reg r
  frame : ∀ p, ¬ Within p (s.reg 4 - 24) 24 → z.mem p = s.mem p

theorem outside {s t : State} {I : Image} {b : W} (ready : Ready I b s t)
    (stack : 24 ≤ (s.reg 4).toNat) (p : W) (out : ¬ Within p (s.reg 4 - 24) 24) :
    t.mem p = s.mem p := by
  rw [ready.memory, SliceGuard.saved, SliceGuard.write_out, SliceGuard.write_out]
  all_goals try unfold Within
  all_goals unfold Within at out
  all_goals simp only [BitVec.toNat_add,BitVec.toNat_sub,show (8 : W).toNat = 8 by rfl,
    show (24 : W).toNat = 24 by rfl, show (16 : W).toNat = 16 by rfl] at *
  all_goals omega

private theorem returnStep {t : State} {I : Image} {a : Nat} {b : W}
    (x : I.a64 = false) (rel : Scan.Decodes I a 4 (regs release))
    (pop : Scan.Decodes I (a+4) 1 ret) (hm : I.In b t.mem)
    (pc : t.rip = b + BitVec.ofNat 64 a) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 2 u t = some (z,exitTrace t.rip (t.reg 4+24)) ∧
      z.rip = t.mem.word (t.reg 4+24) 8 0 ∧ z.reg 4 = (t.reg 4+24)+8 ∧ z.mem = t.mem ∧
      ∀ r : Loc, r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → z.reg r = t.reg r := by
  let v := update t (b + BitVec.ofNat 64 (a+4)) (u 0) release []
  let z : State := ⟨fun l => if l = 4 then v.reg 4 + 8 else v.reg l,
                    v.mem, v.mem.word (v.reg 4) 8 0⟩
  have sp : v.reg 4 = (t.reg 4 + 24) := by
    rfl
  have one : Scan.step bmi (u 0) t = some (v,[quiet t.rip]) :=
    Scan.atOffset bmi x rel hm pc rfl
  have two : Scan.step bmi (u 1) v =
      some (z,[⟨v.rip,v.reg 4,8,false,[]⟩]) := by
    refine Scan.atOffset bmi x pop hm rfl ?_
    simp only [ret,Micro.step,Nat.mod_one]
    rfl
  have rip : v.rip = t.rip + 4 := by
    rw [pc,BitVec.add_assoc]
    change b + BitVec.ofNat 64 (a+4) = _
    rw [BitVec.ofNat_add]; rfl
  rw [sp,rip] at two
  refine ⟨z,?_,rfl,rfl,rfl,?_⟩
  · rw [Scan.run,one]
    simp only [bind,Option.bind,Scan.run,two,pure]
    rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨h4,cf,ofl,zf,sf⟩ := hr
    simp only [z,v,update,release,X86.addFlags,X86.zs,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,setAll,h4,cf,ofl,zf,sf,ite_false]

theorem pclReturn {b : W} {t : State} (hm : pclmul.In b t.mem) (pc : t.rip = b+182)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 2 u t = some (z,exitTrace (b+182) (t.reg 4+24)) ∧
      z.rip = t.mem.word (t.reg 4+24) 8 0 ∧ z.reg 4 = (t.reg 4+24)+8 ∧ z.mem = t.mem ∧
      ∀ r : Loc, r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → z.reg r = t.reg r := by
  have h := returnStep (a := 182) rfl (by decide +kernel) (by decide +kernel) hm pc bmi u
  rw [pc] at h
  exact h

private theorem finish {s t : State} {I : Image} {a : Nat} {b : W}
    (x : I.a64 = false) (rel : Scan.Decodes I a 4 (regs release))
    (pop : Scan.Decodes I (a+4) 1 ret) (ready : Ready I b s t)
    (pc : t.rip = b + BitVec.ofNat 64 a)
    (lo : 24 ≤ (s.reg 4).toNat) (hi : (s.reg 4).toNat + 8 ≤ 2^64)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 2 u t = some (z,exitTrace t.rip (s.reg 4)) ∧ Returned s z := by
  obtain ⟨z,run,rip,stack,mem,kept⟩ := returnStep x rel pop ready.image pc bmi u
  have sp : t.reg 4 + 24 = s.reg 4 := by rw [ready.stack,BitVec.sub_add_cancel]
  rw [sp] at run stack
  refine ⟨z,run,?_,stack,fun r h => (kept r h).trans (ready.kept r h),?_⟩
  · rw [rip,sp]
    apply Abi.word_congr
    intro j hj _
    apply outside ready lo
    rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_sub,
        show (24 : W).toNat = 24 by rfl]
    omega
  · rw [mem]
    exact outside ready lo

theorem pclEmpty {b : W} {s : State} (h : Valid pclmul b s) (zero : s.reg 6 = 0)
    (lo : 24 ≤ (s.reg 4).toNat) (hi : (s.reg 4).toNat + 8 ≤ 2^64)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 9 u s = some (z, (trace b (s.reg 4) ++ [quiet (b+23),quiet (b+26)]) ++
      exitTrace (b+182) (s.reg 4)) ∧ Returned s z := by
  obtain ⟨t,run,r,pc⟩ := pclDispatch h bmi u
  rw [ite_eq_left zero] at pc
  obtain ⟨z,done,post⟩ := finish (a := 182) rfl (by decide +kernel)
    (by decide +kernel) r pc lo hi bmi (fun i => u (i+7))
  rw [pc] at done
  exact ⟨z,Scan.append run done,post⟩

open Kernels.BinaryField.X86

private theorem pclLayout : Kernels.BinaryField.X86.ShiftedPcl.Layout pclmul := by
  constructor <;> decide +kernel

/-- Aligned input and output slices can be disjoint or identical.
Input must survive the spills and output must miss the return slot. -/
structure PclValid (b : W) (s : State) : Prop extends MulScalarInto.Valid pclmul b s where
  lo : 24 ≤ (s.reg 4).toNat
  hi : (s.reg 4).toNat + 8 ≤ 2^64
  src : Pcl.BufferOk (s.reg 7) (s.reg 6).toNat
  dst : Pcl.BufferOk (s.reg 2) (s.reg 6).toNat
  input : Apart (s.reg 7) (16*(s.reg 6).toNat) (s.reg 4 - 24) 24
  output : Apart (s.reg 2) (16*(s.reg 6).toNat) (s.reg 4 - 24) 32
  code : Apart b pclmul.bytes.length (s.reg 2) (16*(s.reg 6).toNat)
  buffers : s.reg 7 = s.reg 2 ∨
    Apart (s.reg 7) (16*(s.reg 6).toNat) (s.reg 2) (16*(s.reg 6).toNat)

structure PclReturned (s z : State) : Prop where
  pc : z.rip = s.mem.word (s.reg 4) 8 0
  sp : z.reg 4 = s.reg 4 + 8
  kept : ∀ r : Loc, r ∉ [0,1,6,4,Loc.cf,Loc.of,Loc.zf,Loc.sf] →
    (r < Loc.v 0 0 ∨ Loc.v 7 0 ≤ r) → z.reg r = s.reg r
  result : ∀ j, j < (s.reg 6).toNat →
    Single.loadElement z.mem (Pcl.ptr (s.reg 2) j) =
      Spec.F128.mul (Single.loadElement s.mem (Pcl.ptr (s.reg 7) j)) (s.reg 9 ++ s.reg 8)
  frame : ∀ a, ¬ Within a (s.reg 4 - 24) 24 →
    ¬ Within a (s.reg 2) (16*(s.reg 6).toNat) → z.mem a = s.mem a

def pclTrace (b sp src dst : W) (n : Nat) :=
  let dispatch := MulScalarInto.trace b sp ++ [quiet (b+23),quiet (b+26)]
  let body := if n = 0 then dispatch else
    (dispatch ++ Kernels.BinaryField.X86.ShiftedPcl.setupEvents b) ++ Kernels.BinaryField.X86.ShiftedPcl.events b src dst 0 n
  body ++ exitTrace (b+182) sp

def pclCost (n : Nat) := if n = 0 then 9 else 24+19*n

private theorem room {b : W} {s : State} (h : PclValid b s) :
    Pcl.Room pclmul b (s.reg 7) (s.reg 2) (s.reg 6).toNat := by
  refine ⟨h.room.fits,?_,h.src,h.dst,h.buffers,h.code⟩
  have sep := h.output
  have fit := h.dst.fits
  unfold Apart at sep
  have lo := h.lo
  have hi := h.hi
  rw [BitVec.toNat_sub,show (24 : W).toNat = 24 by rfl] at sep
  omega

private theorem input_eq {b : W} {s t : State} (h : PclValid b s)
    (r : Ready pclmul b s t) {i : Nat} (lt : i < (s.reg 6).toNat) :
    Single.loadElement t.mem (Pcl.ptr (s.reg 7) i) =
      Single.loadElement s.mem (Pcl.ptr (s.reg 7) i) := by
  apply Pcl.load_eq (h.src.limit lt)
  intro a ha
  apply outside r h.lo
  have inside := h.src.inside lt ha
  have sep := h.input
  unfold Apart at sep
  unfold Within at inside ⊢
  omega

theorem pclNonempty {b : W} {s : State} (h : PclValid b s) (nonempty : s.reg 6 ≠ 0)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (24+19*(s.reg 6).toNat) u s =
      some (z,pclTrace b (s.reg 4) (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧ PclReturned s z := by
  have nz : (s.reg 6).toNat ≠ 0 :=
    fun eq => nonempty (BitVec.eq_of_toNat_eq eq)
  obtain ⟨t,run,r,pc⟩ := pclDispatch h.toValid bmi u
  rw [ite_eq_right nonempty] at pc
  obtain ⟨v,prep,vpc,mem,idx,len,sc,kept⟩ := Kernels.BinaryField.X86.ShiftedPcl.setup pclLayout r.image pc bmi
    (fun j => u (j+7))
  rw [r.kept 6 (by decide)] at len
  rw [r.kept 8 (by decide),r.kept 9 (by decide)] at sc
  have head : Kernels.BinaryField.X86.ShiftedPcl.Head pclmul b (s.reg 7) (s.reg 2) (s.reg 8) (s.reg 9) 0 (s.reg 6).toNat v := by
    refine ⟨by rw [mem]; exact r.image,?_,idx,len,?_,?_,sc⟩
    · rw [Kernels.BinaryField.X86.ShiftedPcl.endPC,ite_eq_right (Ne.symm nz),vpc]
    · exact (kept 7 (by decide) (by decide)).trans (r.kept 7 (by decide))
    · exact (kept 2 (by decide) (by decide)).trans (r.kept 2 (by decide))
  obtain ⟨w,body,post⟩ := Kernels.BinaryField.X86.ShiftedPcl.loop pclLayout (room h) head (s.reg 6).toNat (Nat.zero_add _)
    bmi (fun j => u (j+22))
  obtain ⟨z,done,ret,sp,m,k⟩ := pclReturn post.image post.pc bmi
    (fun j => u (j+(22+19*(s.reg 6).toNat)))
  have stack : w.reg 4 + 24 = s.reg 4 := by
    rw [post.kept 4 (by decide) (by decide),kept 4 (by decide) (by decide),
      r.stack,BitVec.sub_add_cancel]
  rw [stack] at done ret sp
  have frame (a : W) (hs : ¬ Within a (s.reg 4 - 24) 24)
      (hd : ¬ Within a (s.reg 2) (16*(s.reg 6).toNat)) : w.mem a = s.mem a := by
    rw [post.frame a (fun _ _ lt ha => hd (h.dst.inside lt ha)),mem]
    exact outside r h.lo a hs
  simp only [pclTrace,ite_eq_right nz]
  rw [show 24+19*(s.reg 6).toNat = 22+19*(s.reg 6).toNat+2 by omega]
  refine ⟨z,Scan.append (Scan.append (Scan.append run prep) body) done,
    ?_,sp,?_,?_,by rw [m]; exact frame⟩
  · rw [ret]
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
  · intro l hl hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    obtain ⟨h0,h1,h6,h4,flags⟩ := hl
    have safe : l ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨h4,flags⟩
    have other : l ∉ [0,1,6,Loc.cf,Loc.of,Loc.zf,Loc.sf] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨h0,h1,h6,flags⟩
    rw [k l safe,post.kept l other hv,kept l other hv,r.kept l safe]
  · intro j lt
    rw [m,post.result j (Nat.zero_le _) lt,mem,input_eq h r lt]

/-- Entry through RET at any valid length. Cost and trace use only the
length, buffer addresses, stack pointer, and code address. -/
theorem pclAll {b : W} {s : State} (h : PclValid b s) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (pclCost (s.reg 6).toNat) u s =
      some (z,pclTrace b (s.reg 4) (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧ PclReturned s z := by
  by_cases zero : s.reg 6 = 0
  · obtain ⟨z,run,r⟩ := pclEmpty h.toValid zero h.lo h.hi bmi u
    rw [zero]
    refine ⟨z,run,r.pc,r.sp,?_,?_,fun a ha _ => r.frame a ha⟩
    · intro l hl _
      exact r.kept l (fun bad => hl (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bad))))
    · intro j lt
      rw [zero] at lt
      exact False.elim (Nat.not_lt_zero j lt)
  · have nz : (s.reg 6).toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
    rw [pclCost,ite_eq_right nz]
    exact pclNonempty h zero bmi u

/- Nonvacuity at the linked address with nonzero input and scalar. -/
private def place (I : Image) (b : W) (m : Mem) : Mem := fun a =>
  if a.toNat < b.toNat then m a else I.bytes[(a-b).toNat]?.getD (m a)

private theorem mapped (I : Image) (b : W) (m : Mem) (fit : b.toNat + I.bytes.length ≤ 2^64) :
    I.In b (place I b m) := by
  intro k x hx
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  have ge : ¬ (b + BitVec.ofNat 64 k).toNat < b.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [place,ite_eq_right ge,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hx]
  rfl

private def dataMem : Mem := fun a =>
  if a.toNat = 0x8000a then 5 else
  if 0x20000 ≤ a.toNat ∧ a.toNat < 0x20070 ∧ a.toNat % 8 = 0 then
    BitVec.ofNat 8 ((a.toNat-0x20000)/8+1)
  else 0

private def registers : Loc → W
  | 1 | 6 => 7
  | 2 => 0x30000
  | 4 => 0x80008
  | 7 => 0x20000
  | 8 => 0x0123456789abcdef
  | 9 => 0xfedcba9876543210
  | _ => 0

private def pclState : State := ⟨registers,place pclmul pclmulPC dataMem,pclmulPC⟩
def Seven (s : State) :=
  s.reg 6 = 7 ∧ s.reg 7 = 0x20000 ∧ s.reg 2 = 0x30000 ∧
  (s.reg 9 ++ s.reg 8) = 0xfedcba98765432100123456789abcdef#128 ∧
  s.mem.word (s.reg 4) 8 0 = 0x50000 ∧
  ∀ i : Fin 7, Single.loadElement s.mem (Pcl.ptr (s.reg 7) i.val) =
    (BitVec.ofNat 64 (2*i.val+2) ++ BitVec.ofNat 64 (2*i.val+1))

local instance (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

theorem pclPossible : ∃ s, PclValid pclmulPC s ∧ Seven s := by
  refine ⟨pclState,?_,?_⟩
  · refine ⟨⟨mapped pclmul _ dataMem (by decide +kernel),rfl,⟨?_,?_,?_⟩,rfl⟩,
      ?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals decide +kernel
  · unfold Seven
    decide +kernel

end Artifacts.HinokiSelfCheck.ShiftedPcl
