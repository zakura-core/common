import Artifacts.HinokiSelfCheck.ShiftedPcl
import Artifacts.HinokiSelfCheck.ShiftedAvxAll
import Callers.Hinoki.NovelBasis.X86

/-! Whole-array conditions imply both implementations' entry contracts
for every expansion stage. Each call can use fresh stack scratch. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis.X86

structure ArrayReady (I : Image) (b p sp : W) (cap : Nat) (m : Mem) : Prop where
  layout : Layout p sp cap
  lo : 24 ≤ sp.toNat
  hi : sp.toNat + 8 ≤ 2^64
  image : I.In b m
  room : SliceGuard.Room I b (sp-24)
  code : Apart b I.bytes.length p (16*cap)

structure AvxArray (b p sp : W) (cap : Nat) (m : Mem) : Prop extends
    ArrayReady avx2 b p sp cap m where
  constant : m.word (ShiftedAvx.residuePtr b) 8 0 = 0x87
  fits : (ShiftedAvx.residuePtr b).toNat + 8 ≤ 2^64
  stable : Apart (ShiftedAvx.residuePtr b) 8 (sp-24) 24
  readonly : Apart (ShiftedAvx.residuePtr b) 8 p (16*cap)

variable {b p sp : W} {cap log i : Nat} {m m' : Mem} {a : Spec.F128.Element}

private theorem valid {I : Image} (h : ArrayReady I b p sp cap m)
    (f : Frame p sp cap m m') :
    MulScalarInto.Valid I b (entry b p sp (2^i) a m') :=
  ⟨f.image h.image h.room.fits h.room.apart h.code,rfl,h.room,rfl⟩

private theorem splitStage (layout : Layout p sp cap)
    (fits : 2^log ≤ cap) (lt : i < log) : Split p sp cap (2^i) := by
  apply layout.split (Nat.two_pow_pos i)
  have bound := Nat.pow_le_pow_right (n := 2) (by decide) lt
  rw [Nat.pow_succ] at bound
  omega

private theorem count (h : Split p sp cap (2^i)) :
    ((entry b p sp (2^i) a m').reg 6).toNat = 2^i := by
  change (BitVec.ofNat 64 (2^i)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.lt]

theorem pclStage (h : ArrayReady pclmul b p sp cap m) (fits : 2^log ≤ cap)
    (lt : i < log) (f : Frame p sp cap m m') :
    PclValid b (entry b p sp (2^i) a m') := by
  have q := splitStage h.layout fits lt
  refine ⟨valid h f,h.lo,h.hi,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [count q]
  · exact q.src
  · exact q.dst
  · exact q.input
  · exact q.output
  · exact q.apart h.code
  · exact Or.inr q.buffers

theorem avxStage (h : AvxArray b p sp cap m) (fits : 2^log ≤ cap)
    (lt : i < log) (f : Frame p sp cap m m') :
    ShiftedAvx.Valid b (entry b p sp (2^i) a m') := by
  have q := splitStage h.layout fits lt
  refine ⟨valid h.toArrayReady f,h.lo,h.hi,?_,?_,?_,
    (f.word h.fits h.stable h.readonly).trans h.constant,h.fits,h.stable,?_⟩
  all_goals rw [count q]
  · exact ⟨h.room.fits,q.bound,q.src,q.dst,.inr q.buffers,q.apart h.code⟩
  · exact q.input
  · exact q.output
  · exact q.apart h.readonly

end Artifacts.HinokiSelfCheck.Shifted
