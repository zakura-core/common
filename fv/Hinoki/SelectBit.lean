import Hinoki.Ordinary

/-! Select the least set bit of R15:R11, then scale its index by the
16-byte element size. The scans at +0x120 and +0x125 use TZCNT with BMI1 and BSF otherwise. -/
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

private theorem scale (lo hi l h : W) (nz : hi ++ lo ≠ 0#128)
    (lowOk : lo ≠ 0 → l = lo.ctz) (highOk : hi ≠ 0 → h = hi.ctz) :
    narrow (narrow (selected lo l h) <<< 4) = BitVec.ofNat 64 (16 * (hi ++ lo).ctz.toNat) := by
  have bound := ctz_lt nz
  rw [selected_eq _ _ _ _ nz lowOk highOk, narrow_eq (BitVec.ofNat 64 _) (by rw [BitVec.toNat_ofNat]; omega),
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

private def scanInstr (d r : Loc) := X86.Dec.sI .tzcnt [.r d 64, .r r 64]

private theorem scanStep (bmi1 : Bool) (s : State) (u : Loc → W) (base : W)
    (a : Nat) (d r : Loc) (lim : d < 16)
    (prefixByte : Kernel.image.bytes[a]? = some 0xf3)
    (inst : X86.decode (Kernel.image.bytes.drop a) = some (scanInstr d r, 5))
    (op : decode Kernel.image a = some (regs (count d r) [.sf, .of], 5))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a) :
    ∃ t, Scan.step bmi1 u s = some (t,[quiet s.rip]) ∧
      t.rip = base + BitVec.ofNat 64 (a+5) ∧ t.mem = s.mem ∧
      (s.reg r ≠ 0 → t.reg d = (s.reg r).ctz) ∧
      ∀ l : Loc, l ∉ [d,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg l = s.reg l := by
  have cf : d ≠ Loc.cf := Nat.ne_of_lt (Nat.lt_of_lt_of_le lim (by decide))
  have zf : d ≠ Loc.zf := Nat.ne_of_lt (Nat.lt_of_lt_of_le lim (by decide))
  have sf : d ≠ Loc.sf := Nat.ne_of_lt (Nat.lt_of_lt_of_le lim (by decide))
  have ofl : d ≠ Loc.of := Nat.ne_of_lt (Nat.lt_of_lt_of_le lim (by decide))
  cases bmi1
  · have fetched := (Link.fetch_code (a := a) hm (by simp [Kernel.image])
      (show Link.decode Kernel.image.a64 (Kernel.image.bytes.drop a) = some (scanInstr d r, 5)
        from inst)).1
    change (X86.fetch s.mem).code _ = _ at fetched
    rw [← pc] at fetched
    have byte : s.mem s.rip = 0xf3 := by rw [pc, hm a _ prefixByte]
    refine ⟨Scan.bsf s u (base + BitVec.ofNat 64 (a+5)) d r, ?_, rfl, rfl, ?_, ?_⟩
    · rw [Scan.step, ite_eq_left ⟨rfl, byte⟩, fetched]; rfl
    · intro nz
      simp only [Scan.bsf, setAll, ite_eq_right nz, cf,zf,sf,ofl,ite_false,ite_true]
    · intro l h
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨hd,hc,hz,hs,ho⟩ := h
      simp only [Scan.bsf, setAll, hd,hc,hz,hs,ho,ite_false]
  · refine ⟨update s (base + BitVec.ofNat 64 (a+5)) u (count d r) [.sf,.of], ?_, rfl, rfl, ?_, ?_⟩
    · rw [Scan.step, ite_eq_right (by simp)]
      exact Indirect.ordinary ((stepAt rfl op hm pc u).trans rfl)
    · intro _
      simp only [update, count, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        setAll, cf,zf,sf,ofl,ite_false,ite_true]
      exact tzcnt _
    · intro l h
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨hd,hc,hz,hs,ho⟩ := h
      simp only [update, count, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        setAll, hd,hc,hz,hs,ho,ite_false]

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

private def suffix (base : W) := [quiet (base+0x12a), quiet (base+0x12e),
   quiet (base+0x131), quiet (base+0x135)]

private theorem finish (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x12a) (nz : bits s ≠ 0)
    (l : s.reg 11 ≠ 0 → s.reg 12 = (s.reg 11).ctz)
    (h : s.reg 15 ≠ 0 → s.reg 13 = (s.reg 15).ctz) :
    Runs s u (suffix base) (Post base s) := by
  unfold suffix
  rw [← pc]
  apply regStep rfl add hm pc
  refine regStep (base := base) rfl test hm rfl ?_
  refine regStep (base := base) rfl move hm rfl ?_
  refine regStep (base := base) rfl shift hm rfl ?_
  have offset := scale (s.reg 11) (s.reg 15) _ _ nz l h
  have bound := ctz_lt nz
  refine ⟨_, rfl, rfl, rfl, offset, ?_, ?_, ?_⟩
  · change (narrow (narrow (selected (s.reg 11) (s.reg 12) (s.reg 13)) <<< 4)).toNat < _
    rw [offset, BitVec.toNat_ofNat]
    unfold bits at bound
    omega
  · change (narrow (narrow (selected (s.reg 11) (s.reg 12) (s.reg 13)) <<< 4)).toNat % 16 = _
    rw [offset, BitVec.toNat_ofNat]
    unfold bits at bound
    omega
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨_,h13,cf,zf,sf,ofl⟩ := hr
    simp only [update, add64, X86.addFlags, X86.logicFlags, X86.zs, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, setAll, h13, cf, zf, sf, ofl, ite_false]

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x120) (nz : bits s ≠ 0) :
    ∃ t, Scan.run bmi1 6 u s = some (t, events base) ∧ Post base s t := by
  obtain ⟨v, lo, vp, vm, l, lv⟩ := scanStep bmi1 s (u 0) base 0x120 12 11 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hm pc
  obtain ⟨w, hi, wp, wm, h, hw⟩ := scanStep bmi1 v (u 1) base 0x125 13 15 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [vm]; exact hm) vp
  have mapped : Kernel.image.In base w.mem := by rw [wm,vm]; exact hm
  have low : w.reg 11 = s.reg 11 := (hw _ (by decide)).trans (lv _ (by decide))
  have same : bits w = bits s := by rw [bits, low, hw 15 (by decide), lv 15 (by decide)]; rfl
  obtain ⟨t, last, post⟩ := finish w (fun j => u (j+2)) base mapped wp (by rw [same]; exact nz)
    (by rw [low, hw 12 (by decide)]; exact l) (by rw [hw 15 (by decide)]; exact h)
  have r := Scan.lift bmi1 mapped last (by
    simp only [suffix, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | apply Ordinary.silent | apply And.intro
    all_goals decide +kernel)
  rw [pc] at lo
  rw [vp] at hi
  refine ⟨t, ?_, post.pc, post.mem.trans (wm.trans vm), ?_, post.bound, post.aligned, ?_⟩
  · have tailRun := Scan.cons (n := 4) (u := fun j => u (j+1)) (rest := suffix base) hi r
    exact Scan.cons (n := 5) (u := u) lo tailRun
  · rw [post.offset, same]
  · intro a ha
    rw [post.frame a ha]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨h12,h13,cf,zf,sf,ofl⟩ := ha
    rw [hw a (by simp [h13,cf,zf,sf,ofl]), lv a (by simp [h12,cf,zf,sf,ofl])]

end Hinoki.SelectBit
