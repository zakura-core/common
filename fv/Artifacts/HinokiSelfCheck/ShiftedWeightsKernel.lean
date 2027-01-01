import Artifacts.HinokiSelfCheck.ShiftedAvxAll
import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Artifacts.HinokiSelfCheck.ShiftedPcl
import Callers.Hinoki.BinaryWeights.Arithmetic

/-! Instantiate the linked multiply contract on two subranges of the
captured arrays. The return address shares the 32-byte scratch area. -/
namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open ShiftedImages ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.BinaryWeights

def target (q : Config) := q.base + weightsOffset q.avx

def entryImage (q : Config) := if q.avx then avx2 else pclmul
def residue (q : Config) := ShiftedAvx.residuePtr (target q)

structure Loaded (q : Config) (m : Mem) : Prop where
  code : ReadOnly q (target q) (entryImage q).bytes.length
  image : (entryImage q).In (target q) m
  data : q.avx = true → ReadOnly q (residue q) 8
  constant : q.avx = true → m.word (residue q) 8 0 = 0x87

def Clear (q : Config) (p : W) (n : Nat) :=
  Apart (target q) (entryImage q).bytes.length p n ∧
    (q.avx = true → Apart (residue q) 8 p n)

variable {q : Config} {m m' : Mem} {bit len dst : Nat} {s t : State}

theorem Loaded.after {p : W} {n : Nat} (h : Loaded q m) (cl : Clear q p n)
    (f : ∀ a, ¬ Within a p n → m' a = m a) : Loaded q m' := by
  have eq {b : W} {k : Nat} (fit : b.toNat+k ≤ 2^64) (sep : Apart b k p n)
      (j : Nat) (hj : j < k) : m' (b+BitVec.ofNat 64 j) = m (b+BitVec.ofNat 64 j) := by
    apply f
    unfold Apart at sep
    rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine ⟨h.code,?_,h.data,?_⟩
  · intro j x hx
    rw [eq h.code.fits cl.1 j (List.getElem?_eq_some_iff.mp hx).1,h.image j x hx]
  · intro e
    refine Eq.trans ?_ (h.constant e)
    apply Abi.word_congr
    intro j _ hj
    exact eq (h.data e).fits (cl.2 e) _ hj

theorem Loaded.move (h : Loaded q m) (st : Stable q m m') : Loaded q m' := by
  have eq {b : W} {k : Nat} (r : ReadOnly q b k) (j : Nat) (hj : j < k) :
      m' (b+BitVec.ofNat 64 j) = m (b+BitVec.ofNat 64 j) := by
    rcases r with ⟨fit,stack,array,d⟩
    unfold Apart at stack array d
    apply st <;> rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
  refine ⟨h.code,?_,h.data,?_⟩
  · intro j x hx
    rw [eq h.code j (List.getElem?_eq_some_iff.mp hx).1,h.image j x hx]
  · intro e
    refine Eq.trans ?_ (h.constant e)
    apply Abi.word_congr
    intro j _ hj
    exact eq (h.data e) _ hj

def kernelCost (q : Config) (bit len : Nat) :=
  (if q.avx then ShiftedAvx.steps else pclCost) (q.count bit len)

def kernelEvents (q : Config) (bit len dst : Nat) :=
  (if q.avx then ShiftedAvx.trace else pclTrace) (target q) (q.sp-8) (q.src bit) (q.out dst) (q.count bit len)

private theorem pushed (q : Config) (m : Mem) : (q.push m).word (q.sp-8) 8 0 = q.ret := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega),Config.push,Mem.write,BitVec.add_comm (q.sp-8),
    BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  rw [Nat.mul_zero,Nat.zero_add]

private theorem outside (h : Fixed q) (k : Invoke q bit len dst s t (weightsOffset q.avx)) (a : W)
    (out : ¬ Within a (q.sp-32) 32) : t.mem a = s.mem a := by
  rw [k.mem]
  have := h.low
  apply SliceGuard.write_out
  all_goals simp only [Within,BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl,
    show (8 : W).toNat = 8 by rfl] at out ⊢
  all_goals omega

private theorem callee (h : Fixed q) (b : Bounds q bit len dst) (ld : Loaded q t.mem)
    (k : Invoke q bit len dst s t (weightsOffset q.avx)) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (kernelCost q bit len) u t = some (z,kernelEvents q bit len dst) ∧
      (ShiftedAvx.Returned t z ∨ PclReturned t z) := by
  have pos := b.progress
  have le : q.count bit len ≤ len := Nat.min_le_right _ _
  have endRow : q.row bit + q.count bit len ≤ q.nrows := by
    have := q.row_lt bit
    unfold Config.count
    omega
  have cap := b.slots
  have row : (q.src bit).toNat = q.rows.toNat + 16*q.row bit := h.rows.addr (q.row_lt bit)
  have slot : (q.out dst).toNat = q.slots.toNat + 16*dst := h.slots.addr (by omega)
  have src : Pcl.BufferOk (q.src bit) (q.count bit len) :=
    ⟨h.rows.align (q.row_lt bit),by have := h.rows.fits; omega⟩
  have out : Pcl.BufferOk (q.out dst) (q.count bit len) :=
    ⟨h.slots.align (by omega),by have := h.slots.fits; omega⟩
  have sep : Apart (q.src bit) (16*q.count bit len) (q.out dst) (16*q.count bit len) := by
    have a := h.rowsRO.array
    unfold Apart at a ⊢
    omega
  have bound : 16*q.count bit len < 2^64 := by
    have := src.fits
    have := out.fits
    unfold Apart at sep
    omega
  have apart {p : W} {n : Nat} (r : ReadOnly q p n) :
      Apart p n (q.out dst) (16*q.count bit len) := by
    have a := r.array
    unfold Apart at a ⊢
    omega
  have scratch {p : W} {n : Nat} (r : ReadOnly q p n) : Apart p n (q.sp-32) 24 := by
    have a := r.stack
    unfold Apart at a ⊢
    omega
  have input : Apart (q.src bit) (16*q.count bit len) (q.sp-32) 24 := by
    have a := h.rowsRO.stack
    unfold Apart at a ⊢
    omega
  have output : Apart (q.out dst) (16*q.count bit len) (q.sp-32) 32 := by
    have a := h.slotsStack
    unfold Apart at a ⊢
    omega
  have lo : 24 ≤ (q.sp-8).toNat := by
    have := h.low
    rw [BitVec.toNat_sub,show (8 : W).toNat = 8 by rfl]
    omega
  have hi : (q.sp-8).toNat + 8 ≤ 2^64 := by
    have := h.low
    rw [BitVec.toNat_sub,show (8 : W).toNat = 8 by rfl]
    omega
  have length : (t.reg 6).toNat = q.count bit len := by
    rw [k.length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sub : q.sp-8-24 = q.sp-32 := by rw [BitVec.sub_sub]; rfl
  have room : SliceGuard.Room (entryImage q) (target q) (q.sp-32) := by
    refine ⟨ld.code.fits,?_,scratch ld.code⟩
    have := h.low
    rw [BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl]
    omega
  have valid : MulScalarInto.Valid (entryImage q) (target q) t :=
    ⟨ld.image,k.pc,by rw [k.stack,sub]; exact room,k.equal⟩
  have code := apart ld.code
  unfold kernelCost kernelEvents
  cases e : q.avx <;> simp only [entryImage,e,ite_true,Bool.false_eq_true,ite_false] at valid code
  · have v : PclValid (target q) t := by
      refine ⟨valid,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp only [k.stack,k.src,k.dstReg,length,sub]
      · exact lo
      · exact hi
      · exact src
      · exact out
      · exact input
      · exact output
      · exact code
      · exact Or.inr sep
    obtain ⟨z,run,r⟩ := pclAll v bmi u
    rw [k.stack,k.src,k.dstReg,length] at run
    exact ⟨z,run,.inr r⟩
  · have v : ShiftedAvx.Valid (target q) t := by
      refine ⟨valid,?_,?_,?_,?_,?_,ld.constant e,(ld.data e).fits,?_,?_⟩
      all_goals simp only [k.stack,k.src,k.dstReg,length,sub]
      · exact lo
      · exact hi
      · exact ⟨valid.room.fits,bound,src,out,.inr sep,code⟩
      · exact input
      · exact output
      · exact scratch (ld.data e)
      · exact apart (ld.data e)
    obtain ⟨z,run,r⟩ := ShiftedAvx.All v bmi u
    rw [k.stack,k.src,k.dstReg,length] at run
    exact ⟨z,run,.inl r⟩

theorem kernel (h : Fixed q) (b : Bounds q bit len dst) (ld : Loaded q s.mem)
    (k : Invoke q bit len dst s t (weightsOffset q.avx)) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (kernelCost q bit len) u t = some (z,kernelEvents q bit len dst) ∧
      Callers.Hinoki.BinaryWeights.Returned q bit len dst s z := by
  have st : Stable q s.mem t.mem := fun a ha _ _ => outside h k a ha
  obtain ⟨z,run,r⟩ := callee h b (ld.move st) k bmi u
  have length : (t.reg 6).toNat = q.count bit len := by
    have := b.fits
    have le : q.count bit len ≤ len := Nat.min_le_right _ _
    rw [k.length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have same (j : Nat) (hj : j < q.count bit len) :
      Single.loadElement t.mem (Pcl.ptr (q.src bit) j) =
      Single.loadElement s.mem (Pcl.ptr (q.src bit) j) := by
    rw [Config.src,shifted]
    have lt : q.row bit+j < q.nrows := by unfold Config.count at hj; omega
    apply Pcl.load_eq (h.rows.limit lt)
    intro a ha
    apply outside h k
    have inside := h.rows.inside lt ha
    have sep := h.rowsRO.stack
    unfold Apart at sep
    unfold Within at inside ⊢
    omega
  refine ⟨z,run,?_⟩
  rcases r with r|r
  all_goals
    refine ⟨by rw [r.pc,k.stack,k.mem,pushed],by rw [r.sp,k.stack,BitVec.sub_add_cancel],
      (r.kept 13 (by decide) (by decide)).trans k.count,?_,?_,?_⟩
    · intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with e|e|e|e|e|e <;> subst l <;>
        exact (r.kept _ (by decide) (by decide)).trans (k.kept _ (by decide))
    · intro j hj
      have result := r.result
      rw [length,k.src,k.dstReg,k.factor] at result
      rw [result j hj,same j hj]
    · intro a ha ho
      have f := r.frame
      rw [k.stack,k.dstReg,length,BitVec.sub_sub,show (8 : W)+24 = 32 by decide] at f
      exact (f a (by unfold Within at ha ⊢; omega) ho).trans (outside h k a ha)

end Artifacts.HinokiSelfCheck.Shifted.Weights
