import Artifacts.HinokiSelfCheck.ShiftedAvxMath

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Pcl Single Spec.F128
open Wide (half words)
structure Safe (I : Image) (b : W) (s : State) : Prop where
  image : I.In b s.mem
  room : Pcl.Room I b (s.reg 7) (s.reg 2) (s.reg 6).toNat

variable {I : Image} {b : W} {s : State} {i j : Nat} {m : Mem}

theorem mapped (p : Wide.Prefix s i m) (safe : Safe I b s) : I.In b m := by
  intro k x hx
  refine (p.frame _ ?_).trans (safe.image k x hx)
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  have fit := safe.room.fits
  have sep := safe.room.code
  have le := p.le
  unfold Apart at sep
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem source (p : Wide.Prefix s i m) (safe : Safe I b s)
    (lo : i ≤ j) (hi : j < (s.reg 6).toNat) :
    loadElement m (ptr (s.reg 7) j) = loadElement s.mem (ptr (s.reg 7) j) := by
  apply load_eq (safe.room.input.limit hi)
  intro a ha
  apply p.frame
  rw [Within,safe.room.input.addr hi] at ha
  unfold Within
  rcases safe.room.separated with e | sep
  · rw [e] at ha
    omega
  · unfold Apart at sep
    omega

private theorem readback (p : W) (ws : List W) (k : Nat) (hk : k < 4) :
    (m.write p 32 ws).word p 32 k = ws.getD k 0 := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega),Mem.write, BitVec.add_comm p,
    BitVec.add_sub_cancel, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 8*k+j < 2^64 by omega),
    ite_eq_left (by omega),Abi.byteOf_cell, show (8*k+j)/8 = k by omega,
    show (8*k+j)%8 = j by omega]

def stored (m : Mem) (q : W) (t : State) :=
  m.write q 32 [t.reg (.v 3 0),t.reg (.v 3 1),t.reg (.v 3 2),t.reg (.v 3 3)]

theorem extend (p : Wide.Prefix s i m) (safe : Safe I b s) (t : State)
    (le : i+2 ≤ (s.reg 6).toNat)
    (lo : half t 3 0 = mul (loadElement s.mem (ptr (s.reg 7) i)) (s.reg 9 ++ s.reg 8))
    (hi : half t 3 2 = mul (loadElement s.mem (ptr (s.reg 7) (i+1))) (s.reg 9 ++ s.reg 8)) :
    Wide.Prefix s (i+2) (stored m (ptr (s.reg 2) i) t) := by
  have base := safe.room.output.addr (show i < (s.reg 6).toNat by omega)
  have fit := safe.room.output.fits
  have unchanged (a : W) (out : ¬ Within a (ptr (s.reg 2) i) 32) :
      stored m (ptr (s.reg 2) i) t a = m a := by
    rw [Within,base] at out
    exact ite_eq_right (by rw [BitVec.toNat_sub,base]; omega)
  refine ⟨le,?_,?_⟩
  · intro j hj
    have both := words (stored m (ptr (s.reg 2) i) t) (s.reg 2) i
    by_cases eq : j = i
    · subst j
      rw [← both.1,stored,readback _ _ 1 (by decide),readback _ _ 0 (by decide)]
      exact lo
    by_cases eq' : j = i+1
    · subst j
      rw [← both.2,stored,readback _ _ 3 (by decide),readback _ _ 2 (by decide)]
      exact hi
    rw [← p.result j (by omega)]
    apply load_eq (safe.room.output.limit (by omega))
    intro a ha
    apply unchanged
    rw [Within,safe.room.output.addr (show j < (s.reg 6).toNat by omega)] at ha
    rw [Within,base]
    omega
  · intro a out
    unfold Within at out
    rw [unchanged a,p.frame]
    · unfold Within; omega
    · rw [Within,base]; omega

end Artifacts.HinokiSelfCheck.ShiftedAvx
