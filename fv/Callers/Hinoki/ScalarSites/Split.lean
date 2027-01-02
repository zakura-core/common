import Kernels.BinaryField.X86.PclLoop

/-! The expansion sites compute an interior pointer by shifting an element
count four bits. A bound on the entire allocation gives the exact unsigned
count and the alignment and separation of both adjacent halves. -/
namespace Callers.Hinoki.ScalarSites
open Isa Isa.Core Kernels.BinaryField.X86

structure Split (s : State) (i : Nat) (p : W) : Prop where
  sum : s.reg 0 = s.reg 6 + s.reg 6
  length : (s.reg 6).toNat = 2^i
  addr : (s.reg 6 <<< (4 : Nat)) + p = Pcl.ptr p (2^i)
  src : Pcl.BufferOk p (s.reg 6).toNat
  dst : Pcl.BufferOk ((s.reg 6 <<< (4 : Nat)) + p) (s.reg 6).toNat
  buffers : Apart p (16*(s.reg 6).toNat) ((s.reg 6 <<< (4 : Nat)) + p) (16*(s.reg 6).toNat)
  left : ∀ {a}, Within a p (16*(s.reg 6).toNat) → Within a p (16*2^(i+1))
  right : ∀ {a}, Within a ((s.reg 6 <<< (4 : Nat)) + p) (16*(s.reg 6).toNat) →
    Within a p (16*2^(i+1))
  apart : ∀ {q k}, Apart q k p (16*2^(i+1)) →
    Apart q k p (16*(s.reg 6).toNat) ∧
    Apart q k ((s.reg 6 <<< (4 : Nat)) + p) (16*(s.reg 6).toNat)

theorem split {s : State} {i : Nat} {p : W} (len : s.reg 6 = BitVec.ofNat 64 (2^i))
    (double : s.reg 0 = BitVec.ofNat 64 (2^(i+1))) (h : Pcl.BufferOk p (2^(i+1))) :
    Split s i p := by
  have sum : s.reg 0 = s.reg 6 + s.reg 6 := by
    rw [double,len,Nat.pow_succ,Nat.mul_two,BitVec.ofNat_add]
  have twice : (2 : Nat)^(i+1) = 2^i + 2^i := by rw [Nat.pow_succ,Nat.mul_two]
  have pos := Nat.two_pow_pos i
  have fit := h.fits
  have inside : (2 : Nat)^i < 2^(i+1) := by omega
  have length : (s.reg 6).toNat = 2^i := by
    rw [len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : (s.reg 6 <<< (4 : Nat)) + p = Pcl.ptr p (2^i) := by
    rw [BitVec.add_comm,Pcl.ptr]
    congr 1
    rw [Pcl.offset,BitVec.toNat_eq,BitVec.toNat_shiftLeft,length,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mul_comm]
  have midpoint := h.addr inside
  refine ⟨sum,length,addr,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [addr,length,Within,Apart,midpoint]
  · exact ⟨h.aligned,by omega⟩
  · exact ⟨h.align inside,by omega⟩
  · omega
  · intro a ha; omega
  · intro a ha; omega
  · intro q k sep; omega

end Callers.Hinoki.ScalarSites
