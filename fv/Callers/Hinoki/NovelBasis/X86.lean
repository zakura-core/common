import Callers.Hinoki.NovelBasis.Expansion
import Kernels.BinaryField.X86.PclLoop

/-! The x86 ABI boundary for one expansion stage. The larger array
contains both half-slices, and the only allowed scratch writes are to
the 24 bytes below the return slot. -/
namespace Callers.Hinoki.NovelBasis.X86
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

structure Post (s z : State) : Prop where
  result : ∀ j, j < (s.reg 6).toNat →
    Single.loadElement z.mem (Pcl.ptr (s.reg 2) j) =
      mul (Single.loadElement s.mem (Pcl.ptr (s.reg 7) j)) (s.reg 9 ++ s.reg 8)
  frame : ∀ a, ¬ Within a (s.reg 4 - 24) 24 →
    ¬ Within a (s.reg 2) (16*(s.reg 6).toNat) → z.mem a = s.mem a

def entry (b p sp : W) (n : Nat) (a : Element) (m : Mem) : State :=
  let reg : Loc → W
    | 1 | 6 => BitVec.ofNat 64 n
    | 2 => Pcl.ptr p n
    | 4 => sp
    | 7 => p
    | 8 => a.extractLsb' 0 64
    | 9 => a.extractLsb' 64 64
    | _ => 0
  ⟨reg,m,b⟩

structure Layout (p sp : W) (cap : Nat) : Prop where
  array : Pcl.BufferOk p cap
  stack : Apart p (16*cap) (sp-24) 32

def Frame (p sp : W) (cap : Nat) (m m' : Mem) :=
  ∀ a, ¬ Within a (sp-24) 24 → ¬ Within a p (16*cap) → m' a = m a

structure Split (p sp : W) (cap n : Nat) : Prop where
  lt : n < 2^64
  bound : 16*n < 2^64
  src : Pcl.BufferOk p n
  dst : Pcl.BufferOk (Pcl.ptr p n) n
  buffers : Apart p (16*n) (Pcl.ptr p n) (16*n)
  input : Apart p (16*n) (sp-24) 24
  output : Apart (Pcl.ptr p n) (16*n) (sp-24) 32
  apart : ∀ {q k}, Apart q k p (16*cap) → Apart q k (Pcl.ptr p n) (16*n)

variable {p sp b : W} {cap n : Nat} {m m' : Mem} {I : Image}

theorem Layout.split (h : Layout p sp cap) (pos : 0 < n) (fit : n+n ≤ cap) :
    Split p sp cap n := by
  have arr := h.array.fits
  have sep := h.stack
  have eq := h.array.addr (show n < cap by omega)
  unfold Apart at sep
  refine ⟨by omega,by omega,⟨h.array.aligned,by omega⟩,
    ⟨h.array.align (by omega),by omega⟩,Or.inl (by omega),?_,?_,?_⟩
  · unfold Apart; omega
  · unfold Apart; omega
  · intro q k disjoint
    unfold Apart at disjoint ⊢
    omega

private theorem Frame.outside (f : Frame p sp cap m m') {k : Nat}
    (fit : b.toNat+k ≤ 2^64) (stack : Apart b k (sp-24) 24)
    (array : Apart b k p (16*cap)) (j : Nat) (hj : j < k) :
    m' (b+BitVec.ofNat 64 j) = m (b+BitVec.ofNat 64 j) := by
  unfold Apart at stack array
  apply f <;> rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem Frame.image (f : Frame p sp cap m m') (hm : I.In b m)
    (fit : b.toNat+I.bytes.length ≤ 2^64) (stack : Apart b I.bytes.length (sp-24) 24)
    (array : Apart b I.bytes.length p (16*cap)) : I.In b m' := by
  intro j x hx
  rw [f.outside fit stack array j (List.getElem?_eq_some_iff.mp hx).1,hm j x hx]

theorem Frame.word (f : Frame p sp cap m m') (fit : b.toNat+8 ≤ 2^64)
    (stack : Apart b 8 (sp-24) 24) (array : Apart b 8 p (16*cap)) :
    m'.word b 8 0 = m.word b 8 0 := by
  apply Abi.word_congr
  intro j _ hj
  exact f.outside fit stack array _ hj

end Callers.Hinoki.NovelBasis.X86
