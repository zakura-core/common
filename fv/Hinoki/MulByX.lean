import Hinoki.Stores
import Spec.F128

namespace Hinoki
open Isa Isa.Core Isa.X86 Machine

private theorem signMask (x : W) :
    x.sshiftRight 63 = if x.msb then 0xffffffffffffffff#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, decide_eq_false (Nat.not_le.mpr hi)]
  have bit : (if 63+i < 64 then x.getLsbD (63+i) else x.msb) = x.msb := by
    split
    · have : i = 0 := by omega
      subst i
      rw [BitVec.msb_eq_getLsbD_last]
    · rfl
  rw [bit]
  cases x.msb
  · exact BitVec.getLsbD_zero.symm
  · exact (BitVec.getLsbD_allOnes.trans (decide_eq_true hi)).symm

private theorem shift (lo hi : W) :
    (hi ++ lo) <<< 1 = ((hi <<< 1) ||| (lo >>> 63)) ++ (lo + lo) := by
  have twice : lo + lo = lo <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_two]
  rw [twice]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases low : i < 64
  · rw [ite_eq_left low, ite_eq_left (by omega), BitVec.getLsbD_shiftLeft,
      decide_eq_true h, decide_eq_true low]
  rw [ite_eq_right low, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    decide_eq_true h, decide_eq_false (show ¬i < 1 by omega)]
  by_cases edge : i = 64
  · subst i
    rfl
  rw [ite_eq_right (by omega), decide_eq_true (show i-64 < 64 by omega),
    decide_eq_false (show ¬i-64 < 1 by omega), BitVec.getLsbD_of_ge lo _ (by omega),
    show i-1-64 = i-64-1 by omega, Bool.or_false]

/-- The two machine limbs implement polynomial multiplication by X, including
the cross-limb carry, the sign mask and zero extension of a write to ESI. -/
theorem limbs (lo hi : W) :
    ((hi <<< 1) ||| (lo >>> 63)) ++
      ((W.ext ((W.ext (hi.sshiftRight 63) 0 32) &&& 0x87) 0 32) ^^^ (lo + lo)) =
    Spec.F128.mulByX (hi ++ lo) := by
  unfold Spec.F128.mulByX Spec.F128.add
  rw [signMask, shift, BitVec.msb_append, ite_eq_right (show ¬64 = 0 by decide)]
  cases hi.msb
  · rw [BitVec.xor_comm _ (lo + lo)]
    change _ ++ ((lo + lo) ^^^ 0#64) = _ ^^^ 0#128
    rw [BitVec.xor_zero, BitVec.xor_zero]
  · rw [BitVec.xor_comm _ (lo + lo)]
    refine Eq.trans ?_ (BitVec.xor_append (x₁ := (hi <<< 1) ||| (lo >>> 63))
      (y₁ := lo + lo) (x₂ := 0#64) (y₂ := 0x87#64)).symm
    rw [BitVec.xor_zero]
    <;> rfl

def slot (s : State) := s.reg 8 + s.reg 4

def trace (base p : W) : List Event :=
  [quiet base, quiet (base+3), quiet (base+8), quiet (base+11),
   quiet (base+14), quiet (base+18), quiet (base+24),
   writeEvent (base+27) (p+8), writeEvent (base+31) p]

def preserved (s t : State) : Prop :=
  ∀ r : Loc, r ∉ [6, 7, 8, 9, Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r

structure Post (base : W) (s t : State) : Prop where
  exitPC : t.rip = base + 34
  pointer : t.reg 8 = slot s
  doubled : t.reg 7 = s.reg 7 + s.reg 7
  result : t.reg 9 ++ t.reg 6 = Spec.F128.mulByX (s.reg 6 ++ s.reg 7)
  stored : t.mem.word (slot s) 16 1 ++ t.mem.word (slot s) 16 0 =
    Spec.F128.mulByX (s.reg 6 ++ s.reg 7)
  registers : preserved s t
  frame : ∀ a, ¬ Within a (slot s) 16 → t.mem a = s.mem a

theorem possible : image.Possible (·.toNat % 1 = 0) :=
  Link.fits_ok (by decide +kernel)

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Entry at the MOV in the rolling weight update, exit just before CMP.
All choices of undefined flags and all input limbs are allowed. -/
theorem mulByX_correct (s : State) (u : Choices)
    (mapped : image.In s.rip s.mem)
    (fits : image.At (fun _ => True) s.rip)
    (bound : (slot s).toNat + 16 ≤ 2^64)
    (sep : Apart s.rip code.length (slot s) 16) :
    ∃ t, runM X86.fetch .standard 9 u s = some (t, trace s.rip (slot s)) ∧ Post s.rip s t := by
  change Runs s u (trace s.rip (slot s)) (Post s.rip s)
  apply regStep rfl mov mapped (Eq.symm (BitVec.add_zero _))
  refine regStep (base := s.rip) rfl shld ?_ ?_ ?_
  · exact mapped
  · rfl
  refine regStep (base := s.rip) rfl pointer ?_ ?_ ?_
  · exact mapped
  · rfl
  refine regStep (base := s.rip) rfl double ?_ ?_ ?_
  · exact mapped
  · rfl
  refine regStep (base := s.rip) rfl sar ?_ ?_ ?_
  · exact mapped
  · rfl
  refine regStep (base := s.rip) rfl reduceMask ?_ ?_ ?_
  · exact mapped
  · rfl
  refine regStep (base := s.rip) rfl combineLimbs ?_ ?_ ?_
  · exact mapped
  · rfl
  refine stores (base := s.rip) ?_ ?_ fits ?_ ?_ ?_
  · rfl
  · exact mapped
  · exact bound
  · exact sep
  refine ⟨rfl, rfl, rfl, limbs (s.reg 7) (s.reg 6), ?_, ?_, ?_⟩
  · exact (put_read _ _ _ _).trans (limbs (s.reg 7) (s.reg 6))
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h6, h7, h8, h9, cf, zf, sf, ofl⟩ := hr
    simp only [update, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      setAll, zs, logicFlags, addFlags, h6, h7, h8, h9, cf, zf, sf, ofl, ite_false]
  · exact fun a h => put_frame _ _ _ _ a h bound

end Hinoki
