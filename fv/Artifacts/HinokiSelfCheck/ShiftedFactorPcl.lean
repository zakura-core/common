import Artifacts.HinokiSelfCheck.ShiftedCallerImages
import Callers.Hinoki.NovelBasis.FactorSteps

/-! Linked PCLMUL arithmetic in NovelBasis.scaled_at_into. All instruction
offsets below are relative to the function entry, including its prologue. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis.Factor

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem pclD168 : Scan.Decodes novelPcl 168 5 (Pcl.vec 3 (.reg 2) (.c 0)) := by decide +kernel
private theorem pclD173 : Scan.Decodes novelPcl 173 5 (Pcl.vec 5 (.reg 5) (.c 0)) := by decide +kernel
private theorem pclD178 : Scan.Decodes novelPcl 178 4 (Pcl.vec 3 (.reg (.v 3 0)) (.reg (.v 5 0))) := by decide +kernel
private theorem pclD182 : Scan.Decodes novelPcl 182 5 (loadBase) := by decide +kernel
private theorem pclD187 : Scan.Decodes novelPcl 187 6 (fetchL (indexed 1 0) 0) := by decide +kernel
private theorem pclD193 : Scan.Decodes novelPcl 193 4 (Pcl.copy 1 3) := by decide +kernel
private theorem pclD197 : Scan.Decodes novelPcl 197 6 (Pcl.product 1 0 0 0) := by decide +kernel
private theorem pclD203 : Scan.Decodes novelPcl 203 4 (Pcl.copy 2 3) := by decide +kernel
private theorem pclD207 : Scan.Decodes novelPcl 207 6 (Pcl.product 2 1 0 1) := by decide +kernel
private theorem pclD213 : Scan.Decodes novelPcl 213 6 (spill 32 3) := by decide +kernel
private theorem pclD219 : Scan.Decodes novelPcl 219 4 (Pcl.mix 5 3) := by decide +kernel
private theorem pclD223 : Scan.Decodes novelPcl 223 5 (Pcl.vec 3 (Single.shuffle 0) (Single.shuffle 0)) := by decide +kernel
private theorem pclD228 : Scan.Decodes novelPcl 228 4 (Pcl.mix 3 0) := by decide +kernel
private theorem pclD232 : Scan.Decodes novelPcl 232 6 (spill 48 5) := by decide +kernel
private theorem pclD238 : Scan.Decodes novelPcl 238 6 (Pcl.product 3 0 5 0) := by decide +kernel
private theorem pclD244 : Scan.Decodes novelPcl 244 4 (Pcl.copy 0 2) := by decide +kernel
private theorem pclD248 : Scan.Decodes novelPcl 248 6 (Pcl.product 0 1 4 0) := by decide +kernel
private theorem pclD254 : Scan.Decodes novelPcl 254 4 (Pcl.mix 3 1) := by decide +kernel
private theorem pclD258 : Scan.Decodes novelPcl 258 4 (Pcl.mix 3 2) := by decide +kernel
private theorem pclD262 : Scan.Decodes novelPcl 262 4 (Pcl.mix 3 0) := by decide +kernel
private theorem pclD266 : Scan.Decodes novelPcl 266 5 (Pcl.vec 0 (Single.shuffle 3) (Single.shuffle 3)) := by decide +kernel
private theorem pclD271 : Scan.Decodes novelPcl 271 4 (Pcl.mix 0 2) := by decide +kernel
private theorem pclD275 : Scan.Decodes novelPcl 275 6 (Pcl.product 0 0 4 0) := by decide +kernel
private theorem pclD281 : Scan.Decodes novelPcl 281 5 (Pcl.vec 3 Single.zeros (Single.shifted 3)) := by decide +kernel
private theorem pclD286 : Scan.Decodes novelPcl 286 4 (Pcl.mix 3 1) := by decide +kernel
private theorem pclD290 : Scan.Decodes novelPcl 290 4 (Pcl.mix 3 0) := by decide +kernel
private theorem pclD294 : Scan.Decodes novelPcl 294 5 (regs [(8,.reg (.v 3 0))]) := by decide +kernel
private theorem pclD299 : Scan.Decodes novelPcl 299 5 (Pcl.vec 0 (Single.shuffle 3) (Single.shuffle 3)) := by decide +kernel
private theorem pclD304 : Scan.Decodes novelPcl 304 5 (regs [(9,.reg (.v 0 0))]) := by decide +kernel

theorem pclFactor {b : W} {s : State} (hm : novelPcl.In b s.mem)
    (pc : s.rip = b + 168) (stack : Stack novelPcl b (s.reg 4))
    (align : (s.mem.word (s.reg 4 + 8) 8 0 + s.reg 15).toNat % 16 = 0)
    (res : s.reg (.v 4 0) = 0x87) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (pclPre b (s.reg 4) (s.mem.word (s.reg 4 + 8) 8 0 + s.reg 15) (s.mem.word (s.reg 4 + 8) 8 0)) (fun t =>
      t.rip = b + 309 ∧
      (t.reg 9 ++ t.reg 8) = mul (s.reg 5 ++ s.reg 2) (Single.loadElement s.mem (s.mem.word (s.reg 4 + 8) 8 0 + s.reg 15)) ∧
      t.mem = savedMemory false s.mem (s.reg 4) (s.reg 2) (s.reg 5) ∧
      ∀ r ∈ [0,3,4,5,6,12,13,14,15,Loc.mxcsr], t.reg r = s.reg r) := by
  unfold pclPre
  refine Pcl.vector (b := b) rfl pclD168 hm pc ?_
  refine Pcl.vector (b := b) rfl pclD173 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD178 hm rfl ?_
  refine base (b := b) rfl pclD182 hm rfl ?_
  refine read (b := b) rfl pclD187 hm rfl
    (by change s.reg 15 + (s.mem.word (s.reg 4 + 8) 8 0 + 0) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]; exact BitVec.add_zero _) align ?_
  refine Pcl.vector (b := b) rfl pclD193 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD197 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD203 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD207 hm rfl ?_
  refine write (b := b) rfl pclD213 hm rfl stack (by decide) (by decide) ?_
  intro m1 hm1
  refine Pcl.vector (b := b) rfl pclD219 hm1 rfl ?_
  refine Pcl.vector (b := b) rfl pclD223 hm1 rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine Pcl.vector (b := b) rfl pclD228 hm1 rfl ?_
  refine write (b := b) rfl pclD232 hm1 rfl stack (by decide) (by decide) ?_
  intro m2 hm2
  refine Pcl.vector (b := b) rfl pclD238 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD244 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD248 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD254 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD258 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD262 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD266 hm2 rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine Pcl.vector (b := b) rfl pclD271 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD275 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD281 hm2 rfl ?_
  dsimp only
  rw [Single.zero_eq, Single.shift_eq]
  refine Pcl.vector (b := b) rfl pclD286 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD290 hm2 rfl ?_
  refine scalar (b := b) rfl pclD294 hm2 rfl ?_
  refine Pcl.vector (b := b) rfl pclD299 hm2 rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine scalar (b := b) rfl pclD304 hm2 rfl ?_
  refine ⟨_,rfl,rfl,?_,?_,?_⟩
  · let p := (s.mem.word (s.reg 4 + 8) 8 0 + s.reg 15)
    let lo := s.mem.word p 16 0
    let hi := s.mem.word p 16 1
    change value false (s.reg 2) (s.reg 5) lo hi (hi ^^^ lo)
      (s.reg 5 ^^^ s.reg 2) (s.reg (.v 4 0)) = _
    rw [res]
    exact value_swap false _ _ lo hi
  · change (s.mem.write (s.reg 4 + 32) 16 [s.reg 2,s.reg 5]).write (s.reg 4 + 48) 16
      [s.reg 5 ^^^ s.reg 2, 0#64 ^^^ s.reg 5] = _
    rw [BitVec.zero_xor]
    rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pclD350 : Scan.Decodes novelPcl 350 5 (toggle 5) := by decide +kernel
private theorem pclD355 : Scan.Decodes novelPcl 355 6 (fetchL (indexed 14 0) 0) := by decide +kernel
private theorem pclD361 : Scan.Decodes novelPcl 361 6 (fetchL (slot 32) 4) := by decide +kernel
private theorem pclD367 : Scan.Decodes novelPcl 367 4 (Pcl.mix 0 4) := by decide +kernel
private theorem pclD371 : Scan.Decodes novelPcl 371 4 (Pcl.copy 1 4) := by decide +kernel
private theorem pclD375 : Scan.Decodes novelPcl 375 6 (Pcl.product 1 0 0 0) := by decide +kernel
private theorem pclD381 : Scan.Decodes novelPcl 381 6 (Pcl.product 4 1 0 1) := by decide +kernel
private theorem pclD387 : Scan.Decodes novelPcl 387 5 (Pcl.vec 2 (.reg 5) (.c 0)) := by decide +kernel
private theorem pclD392 : Scan.Decodes novelPcl 392 4 (Pcl.mix 2 0) := by decide +kernel
private theorem pclD396 : Scan.Decodes novelPcl 396 6 (fetchL (slot 48) 3) := by decide +kernel
private theorem pclD402 : Scan.Decodes novelPcl 402 6 (Pcl.product 3 0 2 0) := by decide +kernel
private theorem pclD408 : Scan.Decodes novelPcl 408 4 (Pcl.copy 0 4) := by decide +kernel
private theorem pclD412 : Scan.Decodes novelPcl 412 6 (fetchL (slot 16) 2) := by decide +kernel
private theorem pclD418 : Scan.Decodes novelPcl 418 6 (Pcl.product 0 1 2 0) := by decide +kernel
private theorem pclD424 : Scan.Decodes novelPcl 424 4 (Pcl.mix 3 1) := by decide +kernel
private theorem pclD428 : Scan.Decodes novelPcl 428 4 (Pcl.mix 3 4) := by decide +kernel
private theorem pclD432 : Scan.Decodes novelPcl 432 4 (Pcl.mix 3 0) := by decide +kernel
private theorem pclD436 : Scan.Decodes novelPcl 436 5 (Pcl.vec 0 (Single.shuffle 3) (Single.shuffle 3)) := by decide +kernel
private theorem pclD441 : Scan.Decodes novelPcl 441 4 (Pcl.mix 0 4) := by decide +kernel
private theorem pclD445 : Scan.Decodes novelPcl 445 6 (Pcl.product 0 0 2 0) := by decide +kernel
private theorem pclD451 : Scan.Decodes novelPcl 451 5 (Pcl.vec 3 Single.zeros (Single.shifted 3)) := by decide +kernel
private theorem pclD456 : Scan.Decodes novelPcl 456 4 (Pcl.mix 3 1) := by decide +kernel
private theorem pclD460 : Scan.Decodes novelPcl 460 4 (Pcl.mix 3 0) := by decide +kernel
private theorem pclD464 : Scan.Decodes novelPcl 464 5 (regs [(2,.reg (.v 3 0))]) := by decide +kernel
private theorem pclD469 : Scan.Decodes novelPcl 469 5 (Pcl.vec 0 (Single.shuffle 3) (Single.shuffle 3)) := by decide +kernel
private theorem pclD474 : Scan.Decodes novelPcl 474 5 (regs [(5,.reg (.v 0 0))]) := by decide +kernel

theorem pclUpdate {b c d : W} {s : State} (hm : novelPcl.In b s.mem)
    (pc : s.rip = b + 350) (saved : Saved false s c d) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (pclPost b (s.reg 4) (s.reg 14 + s.reg 15)) (fun t =>
      t.rip = b + 479 ∧ t.mem = s.mem ∧
      (t.reg 5 ++ t.reg 2) = mul (d ++ c) ((d ++ c) ^^^ Single.loadElement s.mem (s.reg 14 + s.reg 15)) ∧
      t.reg 12 = s.reg 12 ∧
      (∀ r ∈ [3,4,13,14,15,Loc.mxcsr], t.reg r = s.reg r) ∧
      t.reg (.v 2 0) = 0x87) := by
  unfold pclPost
  refine read (b := b) rfl pclD350 hm pc
    (by change s.reg 15 + (s.reg 14 + 8) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]) (Nat.mod_one _) ?_
  refine read (b := b) rfl pclD355 hm rfl
    (by change s.reg 15 + (s.reg 14 + 0) = _; rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 15)]; exact BitVec.add_zero _) saved.basis ?_
  refine read (b := b) rfl pclD361 hm rfl rfl (aligned saved.aligned (by decide)) ?_
  refine Pcl.vector (b := b) rfl pclD367 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD371 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD375 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD381 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD387 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD392 hm rfl ?_
  refine read (b := b) rfl pclD396 hm rfl rfl (aligned saved.aligned (by decide)) ?_
  refine Pcl.vector (b := b) rfl pclD402 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD408 hm rfl ?_
  refine read (b := b) rfl pclD412 hm rfl rfl (aligned saved.aligned (by decide)) ?_
  refine Pcl.vector (b := b) rfl pclD418 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD424 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD428 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD432 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD436 hm rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine Pcl.vector (b := b) rfl pclD441 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD445 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD451 hm rfl ?_
  dsimp only
  rw [Single.zero_eq, Single.shift_eq]
  refine Pcl.vector (b := b) rfl pclD456 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD460 hm rfl ?_
  refine scalar (b := b) rfl pclD464 hm rfl ?_
  refine Pcl.vector (b := b) rfl pclD469 hm rfl ?_
  dsimp only
  rw [Single.shuffle_eq]
  refine scalar (b := b) rfl pclD474 hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,rfl,?_,saved.residue⟩
  · let p := s.reg 14 + s.reg 15
    let lo := s.mem.word p 16 0
    let hi := s.mem.word p 16 1
    let a := s.mem.word (s.reg 4 + 32) 16 0
    let h := s.mem.word (s.reg 4 + 32) 16 1
    let x := s.mem.word (s.reg 4 + 48) 16 0
    let r := s.mem.word (s.reg 4 + 16) 16 0
    have ha : a = c := saved.lo
    have hh : h = d := saved.hi
    have hx : x = d ^^^ c := saved.mix
    have hr : r = 0x87 := saved.residue
    have hd : s.reg 5 = d := saved.high
    change value false a h (lo ^^^ a) (hi ^^^ h)
      x (s.reg 5 ^^^ s.mem.word (p+8) 8 0 ^^^ (lo ^^^ a)) r = _
    rw [ha, hh, hx, hr, hd, highWord, BitVec.xor_comm lo c, BitVec.xor_comm hi d,
      Single.loadElement, BitVec.xor_append]
    exact value_eq false c d (c ^^^ lo) (d ^^^ hi)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Artifacts.HinokiSelfCheck.Shifted
