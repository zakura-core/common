import Callers.Hinoki.NovelBasis.Stack
import Callers.Hinoki.NovelBasis.End

/-! Both linked loops use the same six pushes and pops. The loop may
change the local stack slots below the saves, including the scratch area
used by the scalar multiplication call. -/
namespace Callers.Hinoki.NovelBasis.Stack
open Isa Isa.Core

variable {sp : W} {s t v : State}

theorem saves_outside (fits : sp.toNat + 144 ≤ 2^64) (a : W) (out : ¬ Within a (sp+72) 48) :
    saves s sp a = s.mem a := by
  change ¬ Within a (loc sp 72) 48 at out
  rw [Within, atLoc fits (by decide)] at out
  unfold saves
  repeat' rw [outside fits (by decide) _ (by omega)]

private theorem read_saved (fits : sp.toNat + 144 ≤ 2^64)
    (keep : ∀ a, Within a (sp+72) 72 → t.mem a = saves s sp a)
    (j : Nat) (lo : 72 ≤ j) (hi : j ≤ 136) :
    t.mem.word (loc sp j) 8 0 = (saves s sp).word (loc sp j) 8 0 := by
  apply Abi.word_congr
  intro k hk _
  apply keep
  change Within _ (loc sp 72) 72
  rw [Within, BitVec.toNat_add (loc sp j), atLoc fits hi, BitVec.toNat_ofNat,
    atLoc fits (by decide)]
  omega

theorem events_eq (fits : sp.toNat + 144 ≤ 2^64)
    (keep : ∀ a, Within a (sp+72) 72 → t.mem a = saves s sp a) (b : W) (a : Nat) :
    End.events b sp a t.mem = End.events b sp a (saves s sp) := by
  have eq := read_saved fits keep
  unfold End.events End.reload
  simp only [show sp + 72 = loc sp 72 from rfl, show sp + 80 = loc sp 80 from rfl,
    show sp + 88 = loc sp 88 from rfl, show sp + 96 = loc sp 96 from rfl,
    show sp + 104 = loc sp 104 from rfl, show sp + 112 = loc sp 112 from rfl,
    eq 72 (by decide) (by decide), eq 80 (by decide) (by decide),
    eq 88 (by decide) (by decide), eq 96 (by decide) (by decide),
    eq 104 (by decide) (by decide), eq 112 (by decide) (by decide)]

structure Restored (s v : State) : Prop where
  pc : v.rip = s.mem.word (s.reg 4) 8 0
  stack : v.reg 4 = s.reg 4 + 8
  keep : ∀ r ∈ [3,5,12,13,14,15,Loc.mxcsr], v.reg r = s.reg r

private theorem same (m : Mem) (i : Nat) (x : W) :
    (write m sp i x).word (loc sp i) 8 0 = x := read_same _ _ _

theorem restore (fits : sp.toNat + 144 ≤ 2^64) (input : s.reg 4 = sp+120)
    (stack : t.reg 4 = sp) (mx : t.reg Loc.mxcsr = s.reg Loc.mxcsr)
    (keep : ∀ a, Within a (sp+72) 72 → t.mem a = saves s sp a)
    (post : End.Post t v) : Restored s v := by
  have eq := read_saved fits keep
  constructor
  · rw [post.pc, stack, input]
    refine (eq 120 (by decide) (by decide)).trans ?_
    apply Abi.word_congr
    intro k hk _
    apply saves_outside fits
    change ¬ Within _ (loc sp 72) 48
    rw [Within, BitVec.toNat_add (loc sp 120), atLoc fits (by decide),
      BitVec.toNat_ofNat, atLoc fits (by decide)]
    omega
  · rw [post.sp, stack, input, BitVec.add_assoc]
    rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact post.mxcsr.trans mx
      | rw [post.bx, stack]; refine (eq 72 (by decide) (by decide)).trans ?_
      | rw [post.bp, stack]; refine (eq 112 (by decide) (by decide)).trans ?_
      | rw [post.r12, stack]; refine (eq 80 (by decide) (by decide)).trans ?_
      | rw [post.r13, stack]; refine (eq 88 (by decide) (by decide)).trans ?_
      | rw [post.r14, stack]; refine (eq 96 (by decide) (by decide)).trans ?_
      | rw [post.r15, stack]; refine (eq 104 (by decide) (by decide)).trans ?_
    all_goals simp (disch := decide) only [saves, same, read_other fits]

end Callers.Hinoki.NovelBasis.Stack
