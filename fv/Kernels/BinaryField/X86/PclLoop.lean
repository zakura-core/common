import Kernels.BinaryField.X86.PclControl

/-! Buffer bounds and element access for the PCLMUL kernels. -/
namespace Kernels.BinaryField.X86.Pcl
open Isa Isa.Core Machine Single

def ptr (p : W) (i : Nat) := p + offset i

structure BufferOk (p : W) (n : Nat) : Prop where
  aligned : p.toNat % 16 = 0
  fits : p.toNat + 16*n ≤ 2^64

structure Room (I : Image) (b src dst : W) (n : Nat) : Prop where
  fits : b.toNat + I.bytes.length ≤ 2^64
  bound : 16*n < 2^64
  input : BufferOk src n
  output : BufferOk dst n
  separated : src = dst ∨ Apart src (16*n) dst (16*n)
  code : Apart b I.bytes.length dst (16*n)

theorem BufferOk.addr {p : W} {i n : Nat} (h : BufferOk p n) (hi : i < n) :
    (ptr p i).toNat = p.toNat + 16*i := by
  have := h.fits
  rw [ptr,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem BufferOk.limit {p : W} {i n : Nat} (h : BufferOk p n) (hi : i < n) :
    (ptr p i).toNat + 16 ≤ 2^64 := by
  have := h.fits
  rw [h.addr hi]
  omega

theorem BufferOk.align {p : W} {i n : Nat} (h : BufferOk p n) (hi : i < n) :
    (ptr p i).toNat % 16 = 0 := by
  rw [h.addr hi]
  have := h.aligned
  omega

theorem BufferOk.disjoint {p q : W} {i n k : Nat} (h : BufferOk p n) (hi : i < n)
    (sep : Apart q k p (16*n)) : Apart q k (ptr p i) 16 := by
  unfold Apart at *
  rw [h.addr hi]
  omega

theorem BufferOk.inside {p a : W} {i n : Nat} (h : BufferOk p n) (hi : i < n)
    (ha : Within a (ptr p i) 16) : Within a p (16*n) := by
  unfold Within at *
  rw [h.addr hi] at ha
  omega

theorem load_eq {m m' : Mem} {p : W} (limit : p.toNat + 16 ≤ 2^64)
    (same : ∀ a, Within a p 16 → m a = m' a) :
    loadElement m p = loadElement m' p := by
  have limb (i : Nat) : m.word p 16 i = m'.word p 16 i := by
    apply Abi.word_congr
    intro j _ hj
    apply same
    rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [loadElement,limb,limb]
  rfl

end Kernels.BinaryField.X86.Pcl
