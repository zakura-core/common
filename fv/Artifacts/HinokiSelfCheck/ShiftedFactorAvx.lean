import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Callers.Hinoki.NovelBasis.FactorSteps

/-! Linked AVX2 arithmetic in NovelBasis.scaled_at_into. All instruction
offsets below are relative to the function entry, including its prologue. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis.Factor

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem avxD169 : Scan.Decodes novelAvx 169 5 (Single.vec 0 (.reg 2) (.c 0)) := by decide +kernel
private theorem avxD174 : Scan.Decodes novelAvx 174 5 (Single.vec 1 (.reg 12) (.c 0)) := by decide +kernel
private theorem avxD179 : Scan.Decodes novelAvx 179 4 (Single.vec 6 (.reg (.v 0 0)) (.reg (.v 1 0))) := by decide +kernel
private theorem avxD183 : Scan.Decodes novelAvx 183 6 (fetchV (indexed 3 0) 16 16 0 1) := by decide +kernel
private theorem avxD189 : Scan.Decodes novelAvx 189 6 (Single.product 2 6 0 0 0) := by decide +kernel
private theorem avxD195 : Scan.Decodes novelAvx 195 6 (Single.product 3 6 1 0 1) := by decide +kernel
private theorem avxD201 : Scan.Decodes novelAvx 201 7 (fetchV (indexed 3 8) 8 1 4 0) := by decide +kernel
private theorem avxD208 : Scan.Decodes novelAvx 208 6 (spill 48 6) := by decide +kernel
private theorem avxD214 : Scan.Decodes novelAvx 214 4 (Single.mix 1 1 6) := by decide +kernel
private theorem avxD218 : Scan.Decodes novelAvx 218 4 (Single.mix 0 4 0) := by decide +kernel
private theorem avxD222 : Scan.Decodes novelAvx 222 6 (spill 32 1) := by decide +kernel
private theorem avxD228 : Scan.Decodes novelAvx 228 6 (Single.product 0 1 0 0 0) := by decide +kernel
private theorem avxD234 : Scan.Decodes novelAvx 234 6 (Single.product 1 3 1 5 0) := by decide +kernel
private theorem avxD240 : Scan.Decodes novelAvx 240 4 (Single.mix 0 0 2) := by decide +kernel
private theorem avxD244 : Scan.Decodes novelAvx 244 4 (Single.mix 0 0 3) := by decide +kernel
private theorem avxD248 : Scan.Decodes novelAvx 248 4 (Single.mix 0 0 1) := by decide +kernel
private theorem avxD252 : Scan.Decodes novelAvx 252 5 (Single.vec 1 (Single.shuffle 0) (Single.shuffle 0)) := by decide +kernel
private theorem avxD257 : Scan.Decodes novelAvx 257 4 (Single.mix 1 3 1) := by decide +kernel
private theorem avxD261 : Scan.Decodes novelAvx 261 6 (Single.product 1 1 0 5 0) := by decide +kernel
private theorem avxD267 : Scan.Decodes novelAvx 267 5 (Single.vec 0 Single.zeros (Single.shifted 0)) := by decide +kernel
private theorem avxD272 : Scan.Decodes novelAvx 272 4 (Single.mix 0 0 2) := by decide +kernel
private theorem avxD276 : Scan.Decodes novelAvx 276 4 (Single.mix 0 1 0) := by decide +kernel
private theorem avxD280 : Scan.Decodes novelAvx 280 6 (regs [(9,.reg (.v 0 1))]) := by decide +kernel
private theorem avxD286 : Scan.Decodes novelAvx 286 5 (regs [(8,.reg (.v 0 0))]) := by decide +kernel

theorem avxFactor {b : W} {s : State} (hm : novelAvx.In b s.mem)
    (pc : s.rip = b + 169) (stack : Stack novelAvx b (s.reg 4))
    (align : (s.reg 3 + s.reg 15).toNat % 16 = 0)
    (res : s.reg (.v 5 0) = 0x87) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (avxPre b (s.reg 4) (s.reg 3 + s.reg 15)) (fun t =>
      t.rip = b + 291 ∧
      (t.reg 9 ++ t.reg 8) = mul (s.reg 12 ++ s.reg 2) (Single.loadElement s.mem (s.reg 3 + s.reg 15)) ∧
      t.mem = savedMemory true s.mem (s.reg 4) (s.reg 2) (s.reg 12) ∧
      ∀ r ∈ [0,3,4,5,6,12,13,14,15,Loc.mxcsr], t.reg r = s.reg r) := by
  unfold avxPre
  refine Single.vector (b := b) rfl avxD169 hm pc ?_
  refine Single.vector (b := b) rfl avxD174 hm rfl ?_
  refine Single.vector (b := b) rfl avxD179 hm rfl ?_
  refine read (b := b) rfl avxD183 hm rfl
    (by change s.reg 15 + (s.reg 3 + 0) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]; exact BitVec.add_zero _) align ?_
  refine Single.vector (b := b) rfl avxD189 hm rfl ?_
  refine Single.vector (b := b) rfl avxD195 hm rfl ?_
  refine read (b := b) rfl avxD201 hm rfl
    (by change s.reg 15 + (s.reg 3 + 8) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]) (Nat.mod_one _) ?_
  refine write (b := b) rfl avxD208 hm rfl stack (by decide) (by decide) ?_
  intro m1 hm1
  refine Single.vector (b := b) rfl avxD214 hm1 rfl ?_
  refine Single.vector (b := b) rfl avxD218 hm1 rfl ?_
  refine write (b := b) rfl avxD222 hm1 rfl stack (by decide) (by decide) ?_
  intro m2 hm2
  refine Single.vector (b := b) rfl avxD228 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD234 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD240 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD244 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD248 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD252 hm2 rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine Single.vector (b := b) rfl avxD257 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD261 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD267 hm2 rfl ?_
  dsimp only
  rw [Single.zero_eq, Single.shift_eq]
  refine Single.vector (b := b) rfl avxD272 hm2 rfl ?_
  refine Single.vector (b := b) rfl avxD276 hm2 rfl ?_
  refine scalar (b := b) rfl avxD280 hm2 rfl ?_
  refine scalar (b := b) rfl avxD286 hm2 rfl ?_
  refine ⟨_,rfl,rfl,?_,?_,?_⟩
  · let p := (s.reg 3 + s.reg 15)
    let lo := s.mem.word p 16 0
    let hi := s.mem.word p 16 1
    change value true (s.reg 2) (s.reg 12) lo hi (s.reg 12 ^^^ s.reg 2)
      (s.mem.word (p+8) 8 0 ^^^ lo) (s.reg (.v 5 0)) = _
    rw [highWord, res]
    exact value_eq true _ _ lo hi
  · change (s.mem.write (s.reg 4 + 48) 16 [s.reg 2,s.reg 12]).write (s.reg 4 + 32) 16
      [s.reg 12 ^^^ s.reg 2, 0#64 ^^^ s.reg 12] = _
    rw [BitVec.zero_xor]
    rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem avxD330 : Scan.Decodes novelAvx 330 5 (toggle 12) := by decide +kernel
private theorem avxD335 : Scan.Decodes novelAvx 335 6 (fetchV (slot 48) 16 16 2 1) := by decide +kernel
private theorem avxD341 : Scan.Decodes novelAvx 341 6 (mixBasis) := by decide +kernel
private theorem avxD347 : Scan.Decodes novelAvx 347 6 (Single.product 1 2 0 0 0) := by decide +kernel
private theorem avxD353 : Scan.Decodes novelAvx 353 6 (Single.product 2 2 1 0 1) := by decide +kernel
private theorem avxD359 : Scan.Decodes novelAvx 359 5 (Single.vec 3 (.reg 12) (.c 0)) := by decide +kernel
private theorem avxD364 : Scan.Decodes novelAvx 364 4 (Single.mix 0 3 0) := by decide +kernel
private theorem avxD368 : Scan.Decodes novelAvx 368 8 (crossSaved) := by decide +kernel
private theorem avxD376 : Scan.Decodes novelAvx 376 6 (fetchV (slot 16) 16 16 5 1) := by decide +kernel
private theorem avxD382 : Scan.Decodes novelAvx 382 6 (Single.product 3 2 1 5 0) := by decide +kernel
private theorem avxD388 : Scan.Decodes novelAvx 388 4 (Single.mix 0 0 1) := by decide +kernel
private theorem avxD392 : Scan.Decodes novelAvx 392 4 (Single.mix 0 0 2) := by decide +kernel
private theorem avxD396 : Scan.Decodes novelAvx 396 4 (Single.mix 0 0 3) := by decide +kernel
private theorem avxD400 : Scan.Decodes novelAvx 400 5 (Single.vec 3 (Single.shuffle 0) (Single.shuffle 0)) := by decide +kernel
private theorem avxD405 : Scan.Decodes novelAvx 405 4 (Single.mix 2 2 3) := by decide +kernel
private theorem avxD409 : Scan.Decodes novelAvx 409 6 (Single.product 2 2 0 5 0) := by decide +kernel
private theorem avxD415 : Scan.Decodes novelAvx 415 5 (Single.vec 0 Single.zeros (Single.shifted 0)) := by decide +kernel
private theorem avxD420 : Scan.Decodes novelAvx 420 4 (Single.mix 0 0 1) := by decide +kernel
private theorem avxD424 : Scan.Decodes novelAvx 424 4 (Single.mix 0 2 0) := by decide +kernel
private theorem avxD428 : Scan.Decodes novelAvx 428 6 (regs [(12,.reg (.v 0 1))]) := by decide +kernel
private theorem avxD434 : Scan.Decodes novelAvx 434 3 (regs advance) := by decide +kernel
private theorem avxD437 : Scan.Decodes novelAvx 437 5 (regs [(2,.reg (.v 0 0))]) := by decide +kernel

theorem avxUpdate {b c d : W} {s : State} (hm : novelAvx.In b s.mem)
    (pc : s.rip = b + 330) (saved : Saved true s c d) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (avxPost b (s.reg 4) (s.reg 14 + s.reg 15)) (fun t =>
      t.rip = b + 442 ∧ t.mem = s.mem ∧
      (t.reg 12 ++ t.reg 2) = mul (d ++ c) ((d ++ c) ^^^ Single.loadElement s.mem (s.reg 14 + s.reg 15)) ∧
      t.reg 13 = s.reg 13 + 1 ∧
      (∀ r ∈ [3,4,5,14,15,Loc.mxcsr], t.reg r = s.reg r) ∧
      t.reg (.v 5 0) = 0x87) := by
  unfold avxPost
  refine read (b := b) rfl avxD330 hm pc
    (by change s.reg 15 + (s.reg 14 + 8) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]) (Nat.mod_one _) ?_
  refine read (b := b) rfl avxD335 hm rfl rfl (aligned saved.aligned (by decide)) ?_
  refine read (b := b) rfl avxD341 hm rfl
    (by change s.reg 15 + (s.reg 14 + 0) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]; exact BitVec.add_zero _) (Nat.mod_one _) ?_
  refine Single.vector (b := b) rfl avxD347 hm rfl ?_
  refine Single.vector (b := b) rfl avxD353 hm rfl ?_
  refine Single.vector (b := b) rfl avxD359 hm rfl ?_
  refine Single.vector (b := b) rfl avxD364 hm rfl ?_
  refine read (b := b) rfl avxD368 hm rfl rfl (Nat.mod_one _) ?_
  refine read (b := b) rfl avxD376 hm rfl rfl (aligned saved.aligned (by decide)) ?_
  refine Single.vector (b := b) rfl avxD382 hm rfl ?_
  refine Single.vector (b := b) rfl avxD388 hm rfl ?_
  refine Single.vector (b := b) rfl avxD392 hm rfl ?_
  refine Single.vector (b := b) rfl avxD396 hm rfl ?_
  refine Single.vector (b := b) rfl avxD400 hm rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine Single.vector (b := b) rfl avxD405 hm rfl ?_
  refine Single.vector (b := b) rfl avxD409 hm rfl ?_
  refine Single.vector (b := b) rfl avxD415 hm rfl ?_
  dsimp only
  rw [Single.zero_eq, Single.shift_eq]
  refine Single.vector (b := b) rfl avxD420 hm rfl ?_
  refine Single.vector (b := b) rfl avxD424 hm rfl ?_
  refine scalar (b := b) rfl avxD428 hm rfl ?_
  refine scalar (b := b) rfl avxD434 hm rfl ?_
  refine scalar (b := b) rfl avxD437 hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,rfl,?_,saved.residue⟩
  · let p := s.reg 14 + s.reg 15
    let lo := s.mem.word p 16 0
    let hi := s.mem.word p 16 1
    let a := s.mem.word (s.reg 4 + 48) 16 0
    let h := s.mem.word (s.reg 4 + 48) 16 1
    let x := s.mem.word (s.reg 4 + 32) 16 0
    let r := s.mem.word (s.reg 4 + 16) 16 0
    have ha : a = c := saved.lo
    have hh : h = d := saved.hi
    have hx : x = d ^^^ c := saved.mix
    have hr : r = 0x87 := saved.residue
    have hd : s.reg 12 = d := saved.high
    change value true a h (a ^^^ lo) (h ^^^ hi)
      (s.reg 12 ^^^ s.mem.word (p+8) 8 0 ^^^ (a ^^^ lo)) x r = _
    rw [ha, hh, hx, hr, hd, highWord, Single.loadElement, BitVec.xor_append]
    exact value_swap true c d (c ^^^ lo) (d ^^^ hi)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Artifacts.HinokiSelfCheck.Shifted
