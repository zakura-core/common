import Hinoki.DotSetup

/-! Continuous runs from reduce + 0x81 to the selected helper or
to the first instruction of the selected PCLMUL-only path. -/
namespace Hinoki.MaskDispatch
open Isa Isa.Core Machine

def frame (s : State) := s.reg 4 - 8 - 72

def wideEvents (b : W) (s : State) :=
  let d := Dot.entry b
  let p := frame s
  DotCall.events b (s.reg 4) ++ DotGuard.startEvents true d p ++ DotSetup.events d p ++
    (DotDispatch.events d 0x3b ++ DotHelperCall.events d p (DotHelperCall.site (s.reg 6)))

structure Helper (b : W) (s t : State) : Prop where
  pc : t.rip = DotHelperCall.helper (s.reg 6) (Dot.entry b)
  sp : t.reg 4 = frame s - 8
  output : t.reg 7 = frame s + 16
  left : t.reg 6 = s.reg 7
  right : t.reg 1 = s.reg 5
  length : t.reg 2 = s.reg 6
  equal : t.reg 8 = t.reg 2
  ret : t.mem.word (frame s - 8) 8 0 =
    Dot.entry b + BitVec.ofNat 64 (DotHelperCall.site (s.reg 6)+8)
  zero : ∀ i : Nat, i < 48 → t.mem (t.reg 7 + BitVec.ofNat 64 i) = 0
  kept : ∀ r : Loc, r ∈ calleeSaved → t.reg r = s.reg r
  memory : ∀ p, ¬ Within p (frame s - 8) 88 → t.mem p = s.mem p

theorem avx2 (bmi1 : Bool) (b : W) (s : State) (u : Choices)
    (h : DotGuard.Valid ReducePrefix.image Dot.image Dot.entry 72 b s)
    (room : 88 ≤ (s.reg 4).toNat) :
    ∃ t, Scan.run bmi1 21 u s = some (t,wideEvents b s) ∧ Helper b s t := by
  obtain ⟨c,v,first,cp,vp,_⟩ := DotGuard.mask_avx2 bmi1 b s u h
  have hm := DotGuard.preserves (by decide) h cp vp
  have pos : (frame s).toNat + 80 = (s.reg 4).toNat := by
    unfold frame
    rw [BitVec.toNat_sub, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl,
      show (72 : W).toNat = 72 by rfl]
    omega
  have safe : DotSetup.Safe (Dot.entry b) (frame s) := by
    have sep : Apart (Dot.entry b) Dot.image.bytes.length (frame s) 80 := h.apart
    unfold Apart at sep
    exact ⟨h.fits, by omega, by unfold Apart; omega⟩
  have sp : v.reg 4 = frame s := vp.stack
  obtain ⟨w,setup,wp⟩ := DotSetup.correct bmi1 (Dot.entry b) v (fun j => u (j+10))
    hm vp.pc (by rw [sp]; exact safe)
  have stack := wp.sp.trans sp
  have length : w.reg 2 = s.reg 6 := wp.count.trans ((vp.arg rfl).trans cp.count)
  obtain ⟨t,call,tp⟩ := DotHelperCall.correct bmi1 (Dot.entry b) w (fun j => u (j+17))
    wp.code wp.pc (by rw [stack]; omega)
  rw [sp] at setup
  rw [stack, length] at call
  have keep (r : Nat) (ok : r < 16) (ne : r ≠ 4) : t.reg r = w.reg r :=
    tp.kept r (Nat.lt_trans ok (by decide)) (by
      change r ∉ ([4,16,19,17,18] : List Nat)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  have output : t.reg 7 = frame s + 16 := by
    rw [keep 7 (by decide) (by decide), wp.output, sp]
  have mem (p : W) (out : ¬ Within p (frame s - 8) 8) :
      t.mem p = if (frame s).toNat+16 ≤ p.toNat ∧ p.toNat < (frame s).toNat+64
        then 0 else v.mem p := by
    rw [tp.frame p (by rw [stack]; exact out), wp.memory, sp, DotSetup.init_eq _ _ _ safe.stack]
  have low : (frame s-8).toNat+8 = (frame s).toNat := by
    rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega
  refine ⟨t, Scan.append (Scan.append first setup) call, ?_, ?_, output, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tp.pc, length]
  · rw [tp.sp, stack]
  · rw [keep 6 (by decide) (by decide), wp.left, vp.left, cp.left]
  · rw [keep 1 (by decide) (by decide), wp.right, show v.reg 0 = c.reg 2 from vp.right, cp.right]
  · rw [keep 2 (by decide) (by decide), length]
  · rw [keep 8 (by decide) (by decide), wp.equal, keep 2 (by decide) (by decide)]
  · rw [← stack, ← length]; exact tp.returnWord
  · intro i hi
    rw [output, mem, ite_eq_left]
    all_goals try unfold Within
    all_goals rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (16 : W).toNat = 16 by rfl]; omega
  · intro r hr
    have ok : r < 32 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 4 ∧ r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] ∧
        r ∉ [0,2,4,Loc.cf,Loc.of,Loc.zf,Loc.sf] := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨small,h1,h2,h4,out,kept⟩ := ok
    rw [tp.kept r small out, wp.kept r hr, vp.kept r kept, cp.kept r h1 h2 h4]
  · intro p out
    unfold Within at out
    have back : (s.reg 4-8).toNat+8 = (s.reg 4).toNat := by
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega
    rw [mem p (by unfold Within; omega), ite_eq_right (by omega), vp.memory]
    change DotGuard.saved c.mem (frame s) (c.reg 6) p = _
    unfold DotGuard.saved
    rw [Prologue.write_out, Prologue.write_out, cp.frame]
    all_goals try unfold Within
    all_goals try simp only [BitVec.toNat_add, show (8 : W).toNat = 8 by rfl,
      show (16 : W).toNat = 16 by rfl]
    all_goals omega

def narrowEvents (b sp : W) :=
  DotCall.events b sp ++ DotGuard.startEvents false (Pcl.Dot.entry b) (sp-8-24) ++
    DotDispatch.events (Pcl.Dot.entry b) 0x17

theorem pclmul (bmi1 : Bool) (b : W) (s : State) (u : Choices)
    (h : DotGuard.Valid Pcl.ReducePrefix.image Pcl.Dot.image Pcl.Dot.entry 24 b s) :
    ∃ t, Scan.run bmi1 10 u s = some (t,narrowEvents b (s.reg 4)) ∧
      t.rip = Pcl.Dot.entry b + BitVec.ofNat 64 (if (s.reg 6).toNat < 2 then 0x1d else 0x3c) ∧
      t.reg 4 = s.reg 4-8-24 ∧ t.reg 7 = s.reg 7 ∧ t.reg 2 = s.reg 5 ∧ t.reg 6 = s.reg 6 ∧
      t.mem.word (s.reg 4-8) 8 0 = b+0x8c ∧
      Pcl.Dot.image.In (Pcl.Dot.entry b) t.mem ∧
      (∀ p, ¬ Within p (s.reg 4 - 32) 32 → t.mem p = s.mem p) ∧
      ∀ r : Loc, r ∈ calleeSaved → t.reg r = s.reg r := by
  obtain ⟨c,v,first,cp,vp,ret⟩ := DotGuard.mask_pclmul bmi1 b s u h
  have hm := DotGuard.preserves (by decide) h cp vp
  obtain ⟨t,branch,pc,mem,keep⟩ := DotDispatch.pclmul bmi1 (Pcl.Dot.entry b) v
    (fun j => u (j+8)) hm vp.pc
  have count := vp.count.trans cp.count
  refine ⟨t, Scan.append first branch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc, count]
  · rw [keep 4 (by decide), vp.stack]; rfl
  · rw [keep 7 (by decide), vp.left, cp.left]
  · rw [keep 2 (by decide), show v.reg 2 = c.reg 2 from vp.right, cp.right]
  · rw [keep 6 (by decide), count]
  · rw [mem, ret]
  · rw [mem]; exact hm
  · intro p out
    have room : 32 ≤ (s.reg 4).toNat := h.stack
    unfold Within at out
    rw [BitVec.toNat_sub, show (32 : W).toNat = 32 by rfl] at out
    rw [mem, vp.memory]
    change DotGuard.saved c.mem (s.reg 4-8-24) (c.reg 6) p = _
    unfold DotGuard.saved
    rw [Prologue.write_out, Prologue.write_out, cp.frame]
    all_goals try unfold Within
    all_goals simp only [BitVec.toNat_add, BitVec.toNat_sub,
      show (8 : W).toNat = 8 by rfl, show (16 : W).toNat = 16 by rfl,
      show (24 : W).toNat = 24 by rfl] <;> omega
  · intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [keep _ (by decide), vp.kept _ (by decide), cp.kept _ (by decide) (by decide) (by decide)]

end Hinoki.MaskDispatch
