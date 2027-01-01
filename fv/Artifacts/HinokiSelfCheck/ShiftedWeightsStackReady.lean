import Artifacts.HinokiSelfCheck.ShiftedWeightsStackLayout
import Artifacts.HinokiSelfCheck.ShiftedWeightsLayout
import Artifacts.HinokiSelfCheck.ShiftedWeightsKernel
import Callers.Hinoki.BinaryWeights.StackFinish
import Callers.Hinoki.BinaryWeights.StackSetup

/-! Entry conditions for the nonempty closure. All data, including both
components of every product, is taken from the incoming state. -/
namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.BinaryWeights

structure Ready (q : Config) (bit len dst : Nat) (s : State) : Prop where
  pc : s.rip = q.base
  stack : s.reg 4 = q.sp+88
  bitReg : s.reg 6 = BitVec.ofNat 64 bit
  length : s.reg 2 = BitVec.ofNat 64 len
  fixed : Fixed q
  bounds : Bounds q bit len dst
  room : Stack.Room (image q) q.base q.sp
  code : ReadOnly q q.base (image q).bytes.length
  mapped : (image q).In q.base s.mem
  loaded : Loaded q s.mem
  inputs : Inputs q s.mem
  ptr : s.mem.word q.dst 8 0 = BitVec.ofNat 64 dst
  fields : Stack.Fields q (s.reg 7) s.mem
  objFit : (s.reg 7).toNat+64 ≤ 2^64
  objStack : Apart (s.reg 7) 64 q.sp 88
  callee : Clear q q.sp 88
  rows : Apart q.rows (16*q.nrows) q.sp 88
  cols : Apart q.cols (16*q.ncols) q.sp 88
  mask : Apart q.mask 8 q.sp 88
  shift : Apart q.shift 1 q.sp 88
  vec : Apart q.vec 24 q.sp 88
  slots : Apart q.slots (16*q.cap) q.sp 96
  dstStack : Apart q.dst 8 q.sp 96

structure Post (q : Config) (bit len dst : Nat) (s z : State) : Prop extends
    Callers.Hinoki.NovelBasis.Stack.Restored s z where
  dstNow : z.mem.word q.dst 8 0 = BitVec.ofNat 64 (dst+len)
  result : ∀ j, j < len → Single.loadElement z.mem (q.out (dst+j)) = q.product s.mem (bit+j)
  frame : ∀ a, ¬ Within a (q.sp-32) 120 → ¬ Within a (q.out dst) (16*len) →
    ¬ Within a q.dst 8 → z.mem a = s.mem a

variable {q : Config} {s t z : State} {bit len dst : Nat}

theorem stackLayout (q : Config) : Stack.Layout (image q) := by
  unfold image
  cases q.avx
  · exact stackPcl
  · exact stackAvx

def enter (q : Config) (s : State) :=
  Stack.startEvents q.base q.sp ++ Stack.setupEvents q (s.reg 7)

theorem beginRun (h : Ready q bit len dst s) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 25 u s = some (t,enter q s) ∧ Stack.Prepared (image q) q bit len s t := by
  have nz : s.reg 2 ≠ 0 := by
    have := h.bounds.positive
    have := h.bounds.fits
    rw [h.length,Ne,BitVec.toNat_eq,BitVec.toNat_ofNat,show (0 : W).toNat = 0 by rfl]
    omega
  obtain ⟨v,first,a⟩ := Stack.start (stackLayout q) h.room h.mapped h.pc h.stack bmi u
  obtain ⟨t,last,p⟩ := Stack.setup (stackLayout q) h.room h.mapped a nz h.bitReg h.length
    h.fields h.objFit h.objStack bmi (fun j => u (j+9))
  exact ⟨t,Scan.append first last,p⟩

theorem data (h : Ready q bit len dst s) (f : Stack.Locals q.sp s.mem t.mem) :
    Inputs q t.mem ∧ t.mem.word q.dst 8 0 = BitVec.ofNat 64 dst := by
  have eq {p : W} {n : Nat} (fit : p.toNat+n ≤ 2^64) (sep : Apart p n q.sp 88)
      {a : W} {size : Nat} (lo : p.toNat ≤ a.toNat) (hi : a.toNat+size ≤ p.toNat+n) :
      t.mem.word a size 0 = s.mem.word a size 0 := by
    apply Abi.word_congr
    intro j _ hj
    apply f
    unfold Apart at sep
    rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have vec := h.fixed.vecRO.fits
  refine ⟨⟨(eq h.fixed.maskRO.fits h.mask (Nat.le_refl _) (Nat.le_refl _)).trans h.inputs.mask,
    (eq h.fixed.shiftRO.fits h.shift (Nat.le_refl _) (Nat.le_refl _)).trans h.inputs.shift,
    (eq vec h.vec ?_ ?_).trans h.inputs.slots,(eq vec h.vec ?_ ?_).trans h.inputs.cap⟩,
    (eq h.fixed.dstFit ?_ (Nat.le_refl _) (Nat.le_refl _)).trans h.ptr⟩
  all_goals try simp only [BitVec.toNat_add,show (8 : W).toNat = 8 by rfl,
    show (16 : W).toNat = 16 by rfl]; omega
  have sep := h.dstStack
  unfold Apart at sep ⊢
  omega

theorem product (h : Ready q bit len dst s) (f : Stack.Locals q.sp s.mem t.mem)
    {j : Nat} (lt : j < len) : q.product t.mem (bit+j) = q.product s.mem (bit+j) := by
  have load {p : W} {n i : Nat} (ok : Pcl.BufferOk p n) (sep : Apart p (16*n) q.sp 88)
      (hi : i < n) : Single.loadElement t.mem (Pcl.ptr p i) =
        Single.loadElement s.mem (Pcl.ptr p i) := by
    apply Pcl.load_eq (ok.limit hi)
    intro a ha
    have := ok.inside hi ha
    unfold Apart at sep
    unfold Within at this
    apply f
    unfold Within; omega
  have col : q.col (bit+j) < q.ncols := by
    have b : Bounds q (bit+j) (len-j) (dst+j) :=
      ⟨by omega,by have := h.bounds.fits; omega,by have := h.bounds.cols; omega,
        by have := h.bounds.slots; omega⟩
    exact b.col_lt
  rw [Config.product,Config.src,Config.column,load h.fixed.rows h.rows (q.row_lt _),
    load h.fixed.cols h.cols col]
  rfl

end Artifacts.HinokiSelfCheck.Shifted.Weights
