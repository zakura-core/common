import Artifacts.HinokiSelfCheck.ShiftedAvxAll
import Artifacts.HinokiSelfCheck.ShiftedPcl
import Callers.Hinoki.ScalarSites.Direct

/-! Common machine contract for straight-line argument blocks. It starts
before the return address is pushed, so all mapping and buffer hypotheses
are on the original memory. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open ShiftedImages
open ShiftedPcl (PclValid PclReturned pclAll pclCost pclTrace)
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.ScalarSites

def entry (c : Site) := if c.avx then avx2 else pclmul
def constantPtr (c : Site) (s : State) := ShiftedAvx.residuePtr (c.target s.rip)

structure Protected (s : State) (dst : W) (len : Nat) (p : W) (k : Nat) : Prop where
  fits : p.toNat+k ≤ 2^64
  stack : Apart p k (s.reg 4-32) 32
  output : Apart p k dst (16*len)

structure Mapped (c : Site) (s : State) (dst : W) (len : Nat) : Prop where
  block : c.image.In s.rip s.mem
  low : 32 ≤ (s.reg 4).toNat
  code : (entry c).In (c.target s.rip) s.mem
  area : Protected s dst len (c.target s.rip) (entry c).bytes.length
  constant : c.avx = true → s.mem.word (constantPtr c s) 8 0 = 0x87
  data : c.avx = true → Protected s dst len (constantPtr c s) 8

structure Safe (c : Site) (q : Args) (s : State) : Prop extends Mapped c s q.dst q.len.toNat where
  src : Pcl.BufferOk q.src q.len.toNat
  dst : Pcl.BufferOk q.dst q.len.toNat
  input : Apart q.src (16*q.len.toNat) (s.reg 4-32) 32
  output : Apart q.dst (16*q.len.toNat) (s.reg 4-32) 32
  buffers : Apart q.src (16*q.len.toNat) q.dst (16*q.len.toNat)

def cost (c : Site) (q : Args) := (if c.avx then ShiftedAvx.steps else pclCost) q.len.toNat

def events (c : Site) (q : Args) (s : State) :=
  (if c.avx then ShiftedAvx.trace else pclTrace) (c.target s.rip) (s.reg 4-8) q.src q.dst q.len.toNat

variable {c : Site} {q : Args} {s t : State} {p : W} {k : Nat}

private theorem outside (h : Safe c q s) (i : Invoked c q s t) (a : W)
    (out : ¬ Within a (s.reg 4-32) 32) : t.mem a = s.mem a := by
  rw [i.mem]
  have := h.low
  apply SliceGuard.write_out
  all_goals simp only [Within,BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl,
    show (8 : W).toNat = 8 by rfl] at out ⊢
  all_goals omega

private theorem unchanged (h : Safe c q s) (i : Invoked c q s t)
    (r : Protected s q.dst q.len.toNat p k) (j : Nat) (hj : j < k) :
    t.mem (p+BitVec.ofNat 64 j) = s.mem (p+BitVec.ofNat 64 j) := by
  apply outside h i
  have fit := r.fits
  have stack := r.stack
  unfold Apart at stack
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem mapped {I : Image} (h : Safe c q s) (i : Invoked c q s t)
    (r : Protected s q.dst q.len.toNat p I.bytes.length) (im : I.In p s.mem) : I.In p t.mem := by
  intro j x hx
  rw [unchanged h i r j (List.getElem?_eq_some_iff.mp hx).1,im j x hx]

private theorem short (a : Apart p k (s.reg 4-32) 32) :
    Apart p k (s.reg 4-32) 24 := by unfold Apart at *; omega

private theorem callee (h : Safe c q s) (i : Invoked c q s t) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (cost c q) u t = some (z,events c q s) ∧
      (ShiftedAvx.Returned t z ∨ PclReturned t z) := by
  have lo : 24 ≤ (s.reg 4-8).toNat := by
    have := h.low
    rw [BitVec.toNat_sub,show (8 : W).toNat = 8 by rfl]
    omega
  have hi : (s.reg 4-8).toNat + 8 ≤ 2^64 := by
    have := h.low
    rw [BitVec.toNat_sub,show (8 : W).toNat = 8 by rfl]
    omega
  have sub : s.reg 4-8-24 = s.reg 4-32 := by rw [BitVec.sub_sub]; rfl
  have room : SliceGuard.Room (entry c) (c.target s.rip) (s.reg 4-32) := by
    refine ⟨h.area.fits,?_,short h.area.stack⟩
    have := h.low
    rw [BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl]
    omega
  have valid : MulScalarInto.Valid (entry c) (c.target s.rip) t :=
    ⟨mapped h i h.area h.code,i.pc,by rw [i.stack,sub]; exact room,i.equal⟩
  have code := h.area.output
  have fits := h.area.fits
  unfold cost events
  cases e : c.avx <;> simp only [entry,e,ite_true,Bool.false_eq_true,ite_false] at valid code fits
  · have v : PclValid (c.target s.rip) t := by
      refine ⟨valid,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp only [i.stack,i.src,i.dst,i.length,sub]
      · exact lo
      · exact hi
      · exact h.src
      · exact h.dst
      · exact short h.input
      · exact h.output
      · exact code
      · exact .inr h.buffers
    obtain ⟨z,run,r⟩ := pclAll v bmi u
    rw [i.stack,i.src,i.dst,i.length] at run
    exact ⟨z,run,.inr r⟩
  · have constant : t.mem.word (constantPtr c s) 8 0 = 0x87 := by
      refine Eq.trans ?_ (h.constant e)
      apply Abi.word_congr
      intro j _ hj
      exact unchanged h i (h.data e) _ hj
    have bound : 16*q.len.toNat < 2^64 := by
      have sep := h.buffers
      have := h.src.fits
      have := h.dst.fits
      unfold Apart at sep
      omega
    have v : ShiftedAvx.Valid (c.target s.rip) t := by
      refine ⟨valid,?_,?_,?_,?_,?_,constant,(h.data e).fits,?_,?_⟩
      all_goals simp only [i.stack,i.src,i.dst,i.length,sub]
      · exact lo
      · exact hi
      · exact ⟨fits,bound,h.src,h.dst,.inr h.buffers,code⟩
      · exact short h.input
      · exact h.output
      · exact short (h.data e).stack
      · exact (h.data e).output
    obtain ⟨z,run,r⟩ := ShiftedAvx.All v bmi u
    rw [i.stack,i.src,i.dst,i.length] at run
    exact ⟨z,run,.inl r⟩

def Executes (c : Site) (q : Args) (s : State) (args : List Event) :=
  ∀ (bmi : Bool) (u : Choices), ∃ z,
    Scan.run bmi (args.length + cost c q) u s = some (z,args ++ events c q s) ∧ Resumed c q s z

theorem executeFrom {args : List Event} {start : State} (h : Safe c q s)
    (invoke : ∀ bmi u, Scan.Runs bmi start u args (Invoked c q s)) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (args.length + cost c q) u start = some (z,args ++ events c q s) ∧
      Resumed c q s z := by
  obtain ⟨t,go,i⟩ := invoke bmi u
  obtain ⟨z,run,r⟩ := callee h i bmi (fun j => u (j+args.length))
  have same (j : Nat) (hj : j < q.len.toNat) :
      Single.loadElement t.mem (Pcl.ptr q.src j) = Single.loadElement s.mem (Pcl.ptr q.src j) := by
    apply Pcl.load_eq (h.src.limit hj)
    intro a ha
    apply outside h i
    have inside := h.src.inside hj ha
    have sep := h.input
    unfold Apart at sep
    unfold Within at inside ⊢
    omega
  refine ⟨z,Scan.append go run,?_⟩
  rcases r with r|r
  all_goals
    refine ⟨by rw [r.pc,i.stack,i.mem,pushed],by rw [r.sp,i.stack,BitVec.sub_add_cancel],
      fun e => (r.kept _ (by decide) (by decide)).trans (i.t14 e),
      fun e => (r.kept _ (by decide) (by decide)).trans (i.t15 e),
      (r.kept _ (by decide) (by decide)).trans i.mx,?_,?_⟩
    · intro j hj
      have result := r.result
      rw [i.length,i.src,i.dst,i.scalar] at result
      rw [result j hj,same j hj]
    · intro a ha ho
      have f := r.frame
      rw [i.stack,i.dst,i.length,BitVec.sub_sub,show (8 : W)+24 = 32 by decide] at f
      exact (f a (by unfold Within at ha ⊢; omega) ho).trans (outside h i a ha)

theorem execute {args : List Event} (h : Safe c q s)
    (invoke : ∀ bmi u, Scan.Runs bmi s u args (Invoked c q s)) : Executes c q s args :=
  executeFrom h invoke

end Artifacts.HinokiSelfCheck.ShiftedSites
