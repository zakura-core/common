import Callers.Hinoki.NovelBasis.LinkedTail
import Callers.Hinoki.NovelBasis.FactorMemory

/-! Loop invariants across the two spills, CALL, and the kernel's stores.
The initialized prefix doubles and both saved halves of the evaluation
point can be reloaded for the next normalization. -/
namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

def Values (q : Config) (i : Nat) (m : Mem) :=
  ∀ j, j < 2^i → X86.view q.p q.cap m j = value q.weight q.factor i j

structure Spilled (q : Config) (i : Nat) (s : State) (c d : W) : Prop where
  point : d ++ c = q.current i
  high : s.reg q.high = d
  lo : s.mem.word (q.sp+(if q.avx then 48 else 32)) 16 0 = c
  hi : s.mem.word (q.sp+(if q.avx then 48 else 32)) 16 1 = d
  mix : s.mem.word (q.sp+(if q.avx then 32 else 48)) 16 0 = d ^^^ c

variable {off : W} {I : Image} {q : Config} {i : Nat} {s t z : State} {c d : W}

theorem spill (h : Safe I q) (st : Stable q s.mem) (v : Values q i s.mem)
    (point : d ++ c = q.current i) (high : t.reg q.high = d)
    (mem : t.mem = Factor.savedMemory q.avx s.mem q.sp c d) :
    Stable q t.mem ∧ Values q i t.mem ∧ Spilled q i t c d := by
  have := h.high
  obtain ⟨⟨lo,hi,mix⟩,frame⟩ := Factor.spillRead q.avx s.mem q.sp c d (by omega)
  refine ⟨?_,?_,⟨point,high,mem ▸ lo,mem ▸ hi,mem ▸ mix⟩⟩
  · intro a l u o
    rw [mem,frame a u,st a l u o]
  · intro j hj
    rw [mem,view_eq h (fun a ha => frame a (h.away a ha).2),v j hj]

theorem Invoke.outside (k : Invoke q i s t off) (h : Safe I q) (a : W)
    (out : ¬ Within a (q.sp-32) 32) : t.mem a = s.mem a := by
  rw [k.mem]
  have := h.low
  apply SliceGuard.write_out
  all_goals simp only [Within,BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl,
    show (8 : W).toNat = 8 by rfl] at out ⊢
  all_goals omega

theorem Invoke.stable (k : Invoke q i s t off) (h : Safe I q) (st : Stable q s.mem) :
    Stable q t.mem := fun a l u o => (k.outside h a l).trans (st a l u o)

private theorem InvokedPost (k : Invoke q i s t off) (post : X86.Post t z) :
    X86.Post (X86.entry (q.base + off) q.p (q.sp-8) (2^i) (q.factor i) t.mem) z := by
  have r := post.result
  have f := post.frame
  rw [k.src,k.dst,k.len,k.factor] at r
  rw [k.stack,k.dst,k.len] at f
  refine ⟨?_,f⟩
  intro j hj
  change Single.loadElement z.mem (Pcl.ptr (Pcl.ptr q.p (2^i)) j) =
    mul (Single.loadElement t.mem (Pcl.ptr q.p j))
      ((q.factor i).extractLsb' 64 64 ++ (q.factor i).extractLsb' 0 64)
  rw [BitVec.extractLsb'_append_extractLsb']
  exact r j hj

theorem returned (h : Safe I q) (lt : i < q.log) (k : Invoke q i s t off)
    (st : Stable q s.mem) (vals : Values q i s.mem) (saved : Spilled q i s c d)
    (keep : Carried s z) (post : X86.Post t z) :
    Stable q z.mem ∧ Values q (i+1) z.mem ∧ Spilled q i z c d := by
  have fit := h.fit lt
  obtain ⟨contract,frame⟩ := X86.refineCall h.layout (Nat.pow_pos (by decide)) fit
    (InvokedPost k post)
  have same (a : W) (l : ¬ Within a (q.sp-32) 32) (o : ¬ Within a q.p (16*q.cap)) :
      z.mem a = s.mem a := by
    refine (frame.weaken fit a ?_ o).trans (k.outside h a l)
    rw [BitVec.sub_sub,show (8 : W)+24 = 32 by decide]
    unfold Within at l ⊢
    omega
  have word (off : W) (ho : off.toNat = 32 ∨ off.toNat = 48) (n : Nat) :
      z.mem.word (q.sp+off) 16 n = s.mem.word (q.sp+off) 16 n := by
    apply Abi.word_congr
    intro j hj hn
    have low := h.low
    have high := h.high
    have sep := h.stack
    unfold Apart at sep
    apply same
    all_goals simp only [Within,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
      show (32 : W).toNat = 32 by rfl] at sep ⊢
    all_goals omega
  refine ⟨fun a l u o => (same a l o).trans (st a l u o),?_,
    ⟨saved.point,(keep _ ?_).trans saved.high,(word _ ?_ _).trans saved.lo,
    (word _ ?_ _).trans saved.hi,(word _ ?_ _).trans saved.mix⟩⟩
  · intro j hj
    rw [Nat.pow_succ,Nat.mul_two] at hj
    rw [view_eq h (fun a ha => k.outside h a (h.away a ha).1)] at contract
    rw [value]
    split
    · rename_i below
      rw [contract.unchanged j (.inl below),vals j below]
    · rename_i above
      have r := contract.result (j-2^i) (by omega)
      rwa [Nat.zero_add,Nat.add_sub_of_le (Nat.le_of_not_gt above),vals _ (by omega)] at r
  · unfold Config.high; split <;> decide
  all_goals split <;> decide

end Callers.Hinoki.NovelBasis.Linked
