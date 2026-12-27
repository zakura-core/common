import Hinoki.Kernel

/-! After XORing one contribution, clear the lowest set bit of R15:R11.
An empty mask transfers control to the weight update, while a nonempty mask
returns to the coordinate scan. -/
namespace Hinoki.ClearBit
open Isa Isa.Core Machine

def coordinate (s : State) : BitVec 128 := s.reg 15 ++ s.reg 11
def clear (x : BitVec 128) := x &&& (x - 1)

theorem decreases (x : BitVec 128) (nz : x ≠ 0) : (clear x).toNat < x.toNat := by
  have pos : 1 ≤ x.toNat := by
    rw [Ne, ← BitVec.toNat_inj] at nz
    change x.toNat ≠ 0 at nz
    omega
  unfold clear
  rw [BitVec.toNat_and]
  apply Nat.lt_of_le_of_lt Nat.and_le_right
  have le : (1 : BitVec 128) ≤ x := by rw [BitVec.le_def]; exact pos
  rw [BitVec.toNat_sub_of_le le]
  change x.toNat - 1 < x.toNat
  omega

/-- An odd number loses bit zero without borrowing. For an even number
the low bit is already clear and subtraction borrows into the upper bits. -/
private theorem clearNat (n : Nat) (nz : n ≠ 0) (j : Nat) :
    (n &&& (n-1)).testBit j = if j = n.trailingZeros then false else n.testBit j := by
  rw [Nat.testBit_and]
  induction j generalizing n with
  | zero =>
    rw [Nat.trailingZeros_def, ite_eq_right nz, Nat.testBit_zero, Nat.testBit_zero]
    by_cases even : n % 2 = 0
    · simp [even]
    · have h : (n-1) % 2 = 0 := by omega
      simp [even, h]
  | succ j ih =>
    rw [Nat.trailingZeros_def, ite_eq_right nz, Nat.testBit_succ, Nat.testBit_succ]
    by_cases even : n % 2 = 0
    · simp only [ite_eq_left even, show (n-1)/2 = n/2-1 by omega, Nat.succ_inj]
      exact ih (n/2) (by omega)
    · rw [ite_eq_right even, show (n-1)/2 = n/2 by omega]
      simp

/-- The bit removed by the loop tail is exactly the one selected by CTZ. -/
theorem bit (x : BitVec 128) (nz : x ≠ 0) (j : Nat) :
    (clear x).getLsbD j = if j = x.ctz.toNat then false else x.getLsbD j := by
  have pos : x.toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq e)
  have le : (1 : BitVec 128) ≤ x := by
    rw [BitVec.le_def]
    change 1 ≤ x.toNat
    omega
  unfold clear
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, BitVec.toNat_and,
    BitVec.toNat_sub_of_le le, BitVec.toNat_ctz_of_ne_zero nz]
  exact clearNat x.toNat pos j

private def ones : W := 0xffffffffffffffff
private def carry (lo : W) := Op.eval (.carry 64) lo ones 0

/-- ADD -1 carries exactly when the low limb is nonzero. In that case the
carry cancels the -1 in the high limb's ADC. -/
private theorem decrement (hi lo : W) :
    Op.eval .adc hi ones (carry lo) ++ (lo + ones) = (hi ++ lo) - (1 : BitVec 128) := by
  have c : (carry lo &&& 1).toNat = if lo.toNat = 0 then 0 else 1 := by
    simp only [carry, Op.eval, show ones.toNat = 2^64-1 by rfl, show (0 : W).toNat = 0 by rfl]
    rw [BitVec.toNat_mod_cancel]
    by_cases h : lo.toNat = 0
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl
  change (hi + ones + (carry lo &&& 1)) ++ (lo + ones) = (hi ++ lo) - (1 : BitVec 128)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_sub, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, c,
    show ones.toNat = 2^64-1 by rfl, show (1 : BitVec 128).toNat = 1 by rfl]
  split <;> omega

private def decLow :=
  let v := E.add (.reg 12) (.c ones)
  (12,v) :: X86.addFlags 64 (.reg 12) (.c ones) (.c 0) v
private def decHigh :=
  let v := E.op .adc (.reg 13) (.c ones) (.reg .cf)
  (13,v) :: X86.addFlags 64 (.reg 13) (.c ones) (.reg .cf) v
private def logic (dst : Loc) (v : E) := (dst,v) :: X86.logicFlags 64 v

private theorem movLo : decode Kernel.image 0x142 = some (regs [(12,.reg 11)],3) := by
  decide +kernel
private theorem add : decode Kernel.image 0x145 = some (regs decLow,4) := by decide +kernel
private theorem movHi : decode Kernel.image 0x149 = some (regs [(13,.reg 15)],3) := by
  decide +kernel
private theorem adc : decode Kernel.image 0x14c = some (regs decHigh,4) := by decide +kernel
private theorem andLo : decode Kernel.image 0x150 =
    some (regs (logic 11 (.and (.reg 11) (.reg 12))),3) := by decide +kernel
private theorem andHi : decode Kernel.image 0x153 =
    some (regs (logic 15 (.and (.reg 15) (.reg 13))),3) := by decide +kernel
private theorem copyLo : decode Kernel.image 0x156 = some (regs [(12,.reg 11)],3) := by
  decide +kernel
private theorem combine : decode Kernel.image 0x159 =
    some (regs (logic 12 (.or (.reg 12) (.reg 15))),3) := by decide +kernel
private theorem jne : decode Kernel.image 0x15c = some
    ({ next := .branch (.op1 .eqz (.reg .zf)) (.add .next (.c 0xffffffffffffffc2)) },2) := by
  decide +kernel
private theorem jump : decode Kernel.image 0x15e =
    some ({ next := .jump (.add .next (.c 0xffffffffffffff0d)) },5) := by decide +kernel

private def maskEvents (base : W) :=
  [quiet (base+0x142), quiet (base+0x145), quiet (base+0x149),
   quiet (base+0x14c), quiet (base+0x150), quiet (base+0x153)]

def Frame (s t : State) : Prop :=
  ∀ r : Loc, r ∉ [11,12,13,15,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r

private theorem joinEq {hi lo x y : W} (a : hi = x) (b : lo = y) :
    hi ++ lo = x ++ y := by rw [a,b]

private theorem highResult (s : State) (pc pc' : W) (u v : Loc → W) :
    (update (update s pc u (logic 11 (.and (.reg 11) (.reg 12))) [])
      pc' v (logic 15 (.and (.reg 15) (.reg 13))) []).reg 15 =
    s.reg 15 &&& s.reg 13 := by rfl

private theorem adcResult (s : State) (pc : W) (u : Loc → W) :
    (update s pc u decHigh []).reg 13 = Op.eval .adc (s.reg 13) ones (s.reg .cf) := by rfl

private theorem carryResult (s : State) (pc pc' : W) (u v : Loc → W) :
    (update (update s pc u decLow []) pc' v [(13,.reg 15)] []).reg .cf =
    carry (s.reg 12) := by
  simp only [update, decLow, X86.addFlags, X86.zs, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, setAll, E.eval, E.reg, E.c, Src.eval, carry,
    show Loc.cf ≠ 13 by decide, show Loc.cf ≠ Loc.sf by decide, show Loc.cf ≠ Loc.zf by decide,
    show Loc.cf ≠ Loc.of by decide, ite_false, ite_true]

private theorem mask (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x142) :
    ∃ t, runM X86.fetch .standard 6 u s = some (t, maskEvents base) ∧
      t.rip = base+0x156 ∧ t.mem = s.mem ∧ coordinate t = clear (coordinate s) ∧ Frame s t := by
  change Runs s u (maskEvents base) fun t =>
    t.rip = base+0x156 ∧ t.mem = s.mem ∧ coordinate t = clear (coordinate s) ∧ Frame s t
  unfold maskEvents
  rw [← pc]
  apply regStep rfl movLo hm pc
  refine regStep (base := base) rfl add ?_ ?_ ?_
  · exact hm
  · rfl
  refine regStep (base := base) rfl movHi ?_ ?_ ?_
  · exact hm
  · rfl
  refine regStep (base := base) rfl adc ?_ ?_ ?_
  · exact hm
  · rfl
  refine regStep (base := base) rfl andLo ?_ ?_ ?_
  · exact hm
  · rfl
  refine regStep (base := base) rfl andHi ?_ ?_ ?_
  · exact hm
  · rfl
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · unfold coordinate clear
    erw [← decrement (s.reg 15) (s.reg 11), BitVec.and_append]
    refine joinEq ?_ ?_
    · rw [highResult, adcResult, carryResult]
      rfl
    · rfl
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h11,h12,h13,h15,cf,zf,sf,ofl⟩ := h
    simp only [update, decLow, decHigh, X86.addFlags, logic, X86.logicFlags, X86.zs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, setAll,
      h11,h12,h13,h15,cf,zf,sf,ofl,ite_false]

private def tailEvents (base : W) (x : BitVec 128) :=
  [quiet (base+0x156), quiet (base+0x159), quiet (base+0x15c)] ++
    if x = 0 then [quiet (base+0x15e)] else []

def events (base : W) (x : BitVec 128) := maskEvents base ++ tailEvents base (clear x)
def exitPC (base : W) (x : BitVec 128) := if x = 0 then base+0x70 else base+0x120

theorem length (base : W) (x : BitVec 128) :
    (events base x).length = if clear x = 0 then 10 else 9 := by
  unfold events tailEvents
  split <;> rfl

private theorem zero (s : State) : s.reg 11 ||| s.reg 15 = 0 ↔ coordinate s = 0 := by
  unfold coordinate
  rw [BitVec.toNat_eq, BitVec.toNat_eq (x := s.reg 15 ++ s.reg 11), BitVec.toNat_or,
    BitVec.toNat_append_eq_mul_add]
  change (s.reg 11).toNat ||| (s.reg 15).toNat = 0 ↔
    (s.reg 15).toNat * 2^64 + (s.reg 11).toNat = 0
  rw [Nat.or_eq_zero_iff]
  omega

private theorem finish (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x156) :
    Runs s u (tailEvents base (coordinate s)) fun t =>
      t.rip = exitPC base (coordinate s) ∧ t.mem = s.mem ∧ coordinate t = coordinate s ∧ Frame s t := by
  let a := update s (base+0x159) (u 0) [(12,.reg 11)] []
  let b := update a (base+0x15c) (u 1) (logic 12 (.or (.reg 12) (.reg 15))) []
  let t := {b with rip := exitPC base (coordinate s)}
  have reg : Frame s t := by
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨_,h12,_,_,cf,zf,sf,ofl⟩ := h
    simp only [t,b,a,update,logic,X86.logicFlags,X86.zs,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,setAll,h12,cf,zf,sf,ofl,ite_false]
  unfold tailEvents
  simp only [List.cons_append, List.nil_append]
  rw [← pc]
  apply regStep rfl copyLo hm pc
  refine regStep (base := base) rfl combine ?_ ?_ ?_
  · exact hm
  · rfl
  let mid := {b with rip := if coordinate s = 0 then base+0x15e else base+0x120}
  apply cons (t := mid)
  · have hm' : Kernel.image.In base b.mem := hm
    erw [stepAt rfl jne hm' rfl]
    change some (State.mk b.reg b.mem (
      if W.ofBool (decide (W.ofBool (decide (s.reg 11 ||| s.reg 15 = 0)) = 0)) = 0
      then base+0x15e else base+0x15e+0xffffffffffffffc2), quiet (base+0x15c)) = _
    rw [BitVec.add_assoc, show (0x15e : W) + 0xffffffffffffffc2 = 0x120 by decide]
    unfold mid
    by_cases h : coordinate s = 0
    · erw [decide_eq_true ((zero s).mpr h), ite_eq_left h]; rfl
    · erw [decide_eq_false (mt (zero s).mp h), ite_eq_right h]; rfl
  split
  next h =>
    apply cons (t := t)
    · have hm' : Kernel.image.In base mid.mem := hm
      have next : mid.rip = base+0x15e := ite_eq_left h
      erw [stepAt rfl jump hm' next]
      change some (State.mk b.reg b.mem (base+0x163+0xffffffffffffff0d), quiet mid.rip) = _
      unfold t exitPC
      rw [next, BitVec.add_assoc, ite_eq_left h]; rfl
    exact ⟨t,rfl,rfl,rfl,rfl,reg⟩
  next h =>
    have eq : mid = t := by
      unfold mid t exitPC
      rw [ite_eq_right h, ite_eq_right h]
    rw [eq]
    exact ⟨t,rfl,rfl,rfl,rfl,reg⟩

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = exitPC base (coordinate t)
  mem : t.mem = s.mem
  value : coordinate t = clear (coordinate s)
  smaller : coordinate s ≠ 0 → (coordinate t).toNat < (coordinate s).toNat
  registers : Frame s t

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base+0x142) :
    Runs s u (events base (coordinate s)) (Post base s) := by
  obtain ⟨b,run,atTest,mem,val,reg⟩ := mask s u base hm pc
  obtain ⟨t,last,atExit,mem',val',reg'⟩ :=
    finish b (fun i => u (i+6)) base (mem.symm ▸ hm) atTest
  unfold Runs events
  rw [← val, List.length_append]
  refine ⟨t,Link.runM_append run last,?_,mem'.trans mem,val'.trans val,?_,?_⟩
  · rw [val',atExit]
  · rw [val',val]
    exact decreases _
  · intro r h
    exact (reg' r h).trans (reg r h)

end Hinoki.ClearBit
