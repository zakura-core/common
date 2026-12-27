import Hinoki.Kernel

/-! Select the least set bit of R15:R11, then scale its index by the
16-byte element size. This path assumes BMI1, so the two encodings at
+0x120 and +0x125 execute TZCNT even when their source is zero. -/
namespace Hinoki.SelectBit
open Isa Isa.Core Machine

private theorem tzAux_eq (w n : Nat) (fits : n < 2^w) :
    tzAux w n = if n = 0 then w else n.trailingZeros := by
  induction w generalizing n with
  | zero =>
    rw [show n = 0 by omega]; rfl
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    rw [tzAux, ih (n/2) (by omega), Nat.trailingZeros_def n]
    repeat' first | omega | split

/-- Connect the CPU model's bounded recursion with Lean's bitvector count,
including the 64 result on an all-zero input. -/
theorem tzcnt (x : W) : Op.tzcnt.eval x 0 0 = x.ctz := by
  change BitVec.ofNat 64 (tzAux 64 x.toNat) = _
  rw [tzAux_eq _ _ x.isLt, BitVec.ctz_eq]
  by_cases h : x = 0
  · subst x; rfl
  · rw [ite_eq_right h, ite_eq_right (show x.toNat ≠ 0 from fun e => h (BitVec.eq_of_toNat_eq e))]

private theorem ctz_lt {w : Nat} {x : BitVec w} (h : x ≠ 0) : x.ctz.toNat < w := by
  rw [BitVec.toNat_ctz_of_ne_zero h]
  exact Nat.trailingZeros_lt_of_lt_two_pow (fun e => h (BitVec.eq_of_toNat_eq e)) x.isLt

private theorem ctz_le (x : W) : x.ctz.toNat ≤ 64 := by
  by_cases h : x = 0
  · subst x; exact Nat.le_refl _
  · exact Nat.le_of_lt (ctz_lt h)

/-- TEST/CMOVNE chooses between a bit in the low word and one in the
high word. This choice agrees with counting across the full 128 bits. -/
theorem ctz_append (lo hi : W) (nz : hi ++ lo ≠ 0#128) :
    (hi ++ lo).ctz.toNat = if lo = 0 then hi.ctz.toNat + 64 else lo.ctz.toNat := by
  rw [BitVec.toNat_ctz_of_ne_zero nz]
  by_cases h : lo = 0
  · subst lo
    have hn : hi ≠ 0 := by intro e; subst hi; exact nz rfl
    rw [ite_eq_left rfl]
    apply Nat.trailingZeros_eq_of_testBit
    · change (hi ++ 0#64).getLsbD _ = true
      rw [BitVec.getLsbD_append, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact BitVec.getLsbD_true_ctz_of_ne_zero hn
    · intro j hj
      change (hi ++ 0#64).getLsbD j = false
      rw [BitVec.getLsbD_append]
      split
      · simp
      · exact BitVec.getLsbD_false_of_lt_ctz (by omega)
  · rw [ite_eq_right h]
    apply Nat.trailingZeros_eq_of_testBit
    · change (hi ++ lo).getLsbD _ = true
      rw [BitVec.getLsbD_append, ite_eq_left (ctz_lt h)]
      exact BitVec.getLsbD_true_ctz_of_ne_zero h
    · intro j hj
      change (hi ++ lo).getLsbD j = false
      rw [BitVec.getLsbD_append, ite_eq_left (Nat.lt_trans hj (ctz_lt h))]
      exact BitVec.getLsbD_false_of_lt_ctz hj

private def narrow (x : W) := x.ext 0 32

private theorem narrow_eq (x : W) (h : x.toNat < 2^32) : narrow x = x := by
  unfold narrow W.ext
  rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt h]
  simp

/-- The TEST and CMOVNE select a scan result using the original low limb.
This is independent of the flags from either scan. -/
def selected (lo lowScan highScan : W) : W :=
  let h := narrow (narrow highScan + 64)
  let zf := Op.eqz.eval (lo &&& lo) 0 0
  narrow (Op.mux.eval (Op.eqz.eval zf 0 0) (narrow lowScan) (narrow h))

/-- Only require a meaningful result for a nonzero operand. This algebraic
lemma also permits arbitrary scan results for a zero operand. Applying it
to a different instruction interpretation needs its own execution proof. -/
theorem selected_eq (lo hi lowScan highScan : W) (nz : hi ++ lo ≠ 0#128)
    (lowOk : lo ≠ 0 → lowScan = lo.ctz) (highOk : hi ≠ 0 → highScan = hi.ctz) :
    selected lo lowScan highScan = BitVec.ofNat 64 (hi ++ lo).ctz.toNat := by
  have l := ctz_le lo
  have h := ctz_le hi
  have small : (hi.ctz + 64).toNat < 2^32 := by
    rw [BitVec.toNat_add, show (64 : W).toNat = 64 by rfl]; omega
  dsimp only [selected]
  rw [BitVec.and_self, ctz_append _ _ nz]
  by_cases z : lo = 0
  · have hn : hi ≠ 0 := by intro e; subst hi; subst lo; exact nz rfl
    rw [highOk hn, narrow_eq hi.ctz (by omega), narrow_eq _ small, narrow_eq _ small,
      ite_eq_left z, show Op.eqz.eval lo 0 0 = 1 by rw [z]; rfl, BitVec.ofNat_add]
    change narrow (hi.ctz + 64) = _
    rw [narrow_eq _ small, BitVec.ofNat_toNat]; rfl
  · rw [lowOk z, narrow_eq lo.ctz (by omega), ite_eq_right z,
      show Op.eqz.eval lo 0 0 = 0 by rw [Op.eval, decide_eq_false z]; rfl]
    change narrow lo.ctz = _
    rw [narrow_eq _ (by omega), BitVec.ofNat_toNat]; rfl

private def chosen (lo hi : W) :=
  selected lo (Op.tzcnt.eval lo 0 0) (Op.tzcnt.eval hi 0 0)

private theorem chosen_eq (lo hi : W) (nz : hi ++ lo ≠ 0#128) :
    chosen lo hi = BitVec.ofNat 64 (hi ++ lo).ctz.toNat :=
  selected_eq _ _ _ _ nz (fun _ => tzcnt _) (fun _ => tzcnt _)

private theorem scale (lo hi : W) (nz : hi ++ lo ≠ 0#128) :
    narrow (narrow (chosen lo hi) <<< 4) = BitVec.ofNat 64 (16 * (hi ++ lo).ctz.toNat) := by
  have bound := ctz_lt nz
  rw [chosen_eq _ _ nz, narrow_eq (BitVec.ofNat 64 _) (by rw [BitVec.toNat_ofNat]; omega),
    narrow_eq _ (by rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private def count (d r : Loc) : List (Loc × E) :=
  let v := E.op1 .tzcnt (.reg r)
  [(d, v), (.cf, .op1 .eqz (.reg r)), (.zf, .op1 .eqz v)]

private def dword (r : Loc) := (E.reg r).ext 0 32
private def add64 :=
  let v := E.add (dword 13) (.c 64)
  (13, v.ext 0 32) :: X86.addFlags 32 (dword 13) (.c 64) (.c 0) v
private def select := E.mux (.op1 .eqz (.reg .zf)) (dword 12) (dword 13)
private def scaled := (dword 13).shl 4

private theorem low : decode Kernel.image 0x120 =
    some (regs (count 12 11) [.sf, .of], 5) := by decide +kernel
private theorem high : decode Kernel.image 0x125 =
    some (regs (count 13 15) [.sf, .of], 5) := by decide +kernel
private theorem add : decode Kernel.image 0x12a = some (regs add64, 4) := by decide +kernel
private theorem test : decode Kernel.image 0x12e =
    some (regs (X86.logicFlags 64 (.and (.reg 11) (.reg 11))), 3) := by decide +kernel
private theorem move : decode Kernel.image 0x131 =
    some (regs [(13, select.ext 0 32)], 4) := by decide +kernel
private theorem shift : decode Kernel.image 0x135 = some (regs
    ([(13, scaled.ext 0 32), (.cf, (dword 13).ext 28 1)] ++ X86.zs 32 scaled) [.of], 4) := by
  decide +kernel

def events (base : W) :=
  [quiet (base+0x120), quiet (base+0x125), quiet (base+0x12a), quiet (base+0x12e),
   quiet (base+0x131), quiet (base+0x135)]

def bits (s : State) : BitVec 128 := s.reg 15 ++ s.reg 11

/-- The coordinate passed to the accumulation step. -/
def index (s : State) (nz : bits s ≠ 0) : Fin 128 := ⟨(bits s).ctz.toNat, ctz_lt nz⟩

theorem first (s : State) (nz : bits s ≠ 0) :
    (bits s).getLsbD (index s nz).val = true ∧
    ∀ j < (index s nz).val, (bits s).getLsbD j = false :=
  ⟨BitVec.getLsbD_true_ctz_of_ne_zero nz, fun _ h => BitVec.getLsbD_false_of_lt_ctz h⟩

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x139
  mem : t.mem = s.mem
  offset : t.reg 13 = BitVec.ofNat 64 (16 * (bits s).ctz.toNat)
  bound : (t.reg 13).toNat < 2048
  aligned : (t.reg 13).toNat % 16 = 0
  frame : ∀ r : Loc, r ∉ [12,13,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x120) (nz : bits s ≠ 0) :
    ∃ t, runM X86.fetch .standard 6 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply regStep rfl low hm pc
  refine regStep (base := base) rfl high hm rfl ?_
  refine regStep (base := base) rfl add hm rfl ?_
  refine regStep (base := base) rfl test hm rfl ?_
  refine regStep (base := base) rfl move hm rfl ?_
  refine regStep (base := base) rfl shift hm rfl ?_
  have offset := scale (s.reg 11) (s.reg 15) nz
  have bound := ctz_lt nz
  refine ⟨_, rfl, rfl, rfl, offset, ?_, ?_, ?_⟩
  · change (narrow (narrow (chosen (s.reg 11) (s.reg 15)) <<< 4)).toNat < _
    rw [offset, BitVec.toNat_ofNat]
    unfold bits at bound
    omega
  · change (narrow (narrow (chosen (s.reg 11) (s.reg 15)) <<< 4)).toNat % 16 = _
    rw [offset, BitVec.toNat_ofNat]
    unfold bits at bound
    omega
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h12,h13,cf,zf,sf,ofl⟩ := h
    simp only [update, count, add64, X86.addFlags, X86.logicFlags, X86.zs, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, setAll, h12, h13, cf, zf, sf, ofl, ite_false]

end Hinoki.SelectBit
