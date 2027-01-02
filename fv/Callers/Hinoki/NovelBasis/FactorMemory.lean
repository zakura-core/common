import Callers.Hinoki.NovelBasis.Factor

/-! Two vector spills are disjoint, and together affect only the 32 bytes
at stack offsets 32 through 63. -/
namespace Callers.Hinoki.NovelBasis.Factor
open Isa Isa.Core Kernels.BinaryField.X86

private theorem readPair (m : Mem) (p c d : W) :
    (m.write p 16 [c,d]).word p 16 0 = c ∧ (m.write p 16 [c,d]).word p 16 1 = d := by
  have h := Single.load_store m p (d ++ c)
  simp only [Single.loadElement, Single.storeElement, BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_left] at h
  constructor
  · simpa only [BitVec.extractLsb'_append_eq_right] using
      congrArg (fun x => x.extractLsb' 0 64) h
  · simpa only [BitVec.extractLsb'_append_eq_left] using
      congrArg (fun x => x.extractLsb' 64 64) h

private theorem outside (m : Mem) (p c d a : W) (fits : p.toNat + 16 ≤ 2^64)
    (out : ¬ Within a p 16) : m.write p 16 [c,d] a = m a := by
  simpa only [Single.storeElement, BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_left] using Single.store_out m p (d ++ c) a fits out

theorem spillRead (avx : Bool) (m : Mem) (sp c d : W) (fits : sp.toNat + 64 ≤ 2^64) :
    let w := savedMemory avx m sp c d
    (w.word (sp+(if avx then 48 else 32)) 16 0 = c ∧
     w.word (sp+(if avx then 48 else 32)) 16 1 = d ∧
     w.word (sp+(if avx then 32 else 48)) 16 0 = d ^^^ c) ∧
    ∀ a, ¬ Within a (sp+32) 32 → w a = m a := by
  let p := sp + (if avx then 48 else 32)
  let q := sp + (if avx then 32 else 48)
  let v := m.write p 16 [c,d]
  have order : (p.toNat = sp.toNat + 48 ∧ q.toNat = sp.toNat + 32) ∨
      (p.toNat = sp.toNat + 32 ∧ q.toNat = sp.toNat + 48) := by
    cases avx <;> simp [p,q,BitVec.toNat_add] <;> omega
  have bound : q.toNat + 16 ≤ 2^64 := by omega
  have keep (k : Nat) : (v.write q 16 [d ^^^ c,d]).word p 16 k = v.word p 16 k := by
    apply Abi.word_congr
    intro j _ hj
    apply outside _ _ _ _ _ bound
    rw [Within, BitVec.toNat_add (x := p), BitVec.toNat_ofNat]
    omega
  dsimp only [savedMemory]
  rw [show (if avx then sp+48 else sp+32) = p by cases avx <;> rfl,
    show (if avx then sp+32 else sp+48) = q by cases avx <;> rfl]
  refine ⟨⟨(keep 0).trans (readPair m p c d).1, (keep 1).trans (readPair m p c d).2,
    (readPair v q (d ^^^ c) d).1⟩, ?_⟩
  intro a out
  have h : (sp+32).toNat = sp.toNat + 32 := by simp [BitVec.toNat_add]; omega
  rw [Within, h] at out
  exact (outside v q (d ^^^ c) d a bound (by unfold Within; omega)).trans
    (outside m p c d a (by omega) (by unfold Within; omega))

end Callers.Hinoki.NovelBasis.Factor
