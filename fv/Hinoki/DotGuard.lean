import Hinoki.DotCall

/-! At the first dot call, both lengths come from RCX. Follow the
two spill stores, CMP and JNE in the linked code. No assumption about
the panic handler is needed when the lengths agree. -/
namespace Hinoki.DotGuard
open Isa Isa.Core Machine

private def spill (offset : W) (r : Loc) : Micro :=
  { acc := some { addr := .add (.reg 4) (.c offset), size := 8, store := [.reg r] } }

private def compareLengths :=
  X86.subFlags 64 (.reg 6) (.reg 1) (.c 0) (.sub (.reg 6) (.reg 1))

private def jne (disp : W) : Micro :=
  { next := .branch (.op1 .eqz (.reg .zf)) (.add .next (.c disp)) }

private structure Layout (I : Image) (a : Nat) (disp : W) : Prop where
  x : I.a64 = false
  first : Scan.Decodes I a 5 (spill 8 6)
  second : Scan.Decodes I (a+5) 5 (spill 16 1)
  cmp : Scan.Decodes I (a+10) 3 (regs compareLengths)
  branch : Scan.Decodes I (a+13) 6 (jne disp)

private theorem avxLayout : Layout Dot.image 10 0x8c := by
  constructor <;> decide +kernel

private theorem pclLayout : Layout Pcl.Dot.image 4 0x1b2 := by
  constructor <;> decide +kernel

def events (base sp : W) (a : Nat) :=
  let pc := fun i => base + BitVec.ofNat 64 i
  [Prologue.store (pc a) (sp+8), Prologue.store (pc (a+5)) (sp+16),
   quiet (pc (a+10)), quiet (pc (a+13))]

def saved (m : Mem) (sp n : W) := (m.write (sp+8) 8 [n]).write (sp+16) 8 [n]

structure Room (I : Image) (base sp : W) : Prop where
  fits : base.toNat + I.bytes.length ≤ 2^64
  stack : sp.toNat + 24 ≤ 2^64
  apart : Apart base I.bytes.length sp 24

private theorem mapped {I : Image} {base sp : W} {m : Mem}
    (hm : I.In base m) (safe : Room I base sp) (v : W)
    {d : W} (small : d.toNat ≤ 16) : I.In base (m.write (sp+d) 8 [v]) := by
  intro k b h
  have hk := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨fit, stack, sep⟩ := safe
  refine (Prologue.write_out _ _ _ _ ?_ ?_).trans (hm k b h)
  · rw [BitVec.toNat_add]; omega
  · unfold Apart at sep
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private def checked (s : State) (next : W) (u : Loc → W) :=
  { update s next u compareLengths [] with mem := saved s.mem (s.reg 4) (s.reg 6) }

private theorem guard {I : Image} {base disp : W} {a : Nat}
    (bmi1 : Bool) (h : Layout I a disp) (s : State) (u : Choices)
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (safe : Room I base (s.reg 4)) (eq : s.reg 1 = s.reg 6) :
    Scan.run bmi1 4 u s = some (checked s (base + BitVec.ofNat 64 (a+19)) (u 2),
      events base (s.reg 4) a) := by
  let pos := fun i => base + BitVec.ofNat 64 i
  let v := {s with rip := pos (a+5), mem := s.mem.write (s.reg 4+8) 8 [s.reg 6]}
  let w := {s with rip := pos (a+10), mem := saved s.mem (s.reg 4) (s.reg 6)}
  let z := update w (pos (a+13)) (u 2) compareLengths []
  have hv : I.In base v.mem := mapped hm safe (s.reg 6) (by decide)
  have hw : I.In base w.mem := mapped hv safe (s.reg 6) (by decide)
  have one : Scan.step bmi1 (u 0) s =
      some (v, [Prologue.store (pos a) (s.reg 4+8)]) := by
    refine Scan.atOffset bmi1 h.x h.first hm pc ?_
    simp only [spill, Micro.step, Nat.mod_one]
    change some (v, Prologue.store s.rip (s.reg 4+8)) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v =
      some (w, [Prologue.store (pos (a+5)) (s.reg 4+16)]) := by
    refine Scan.atOffset bmi1 h.x h.second hv rfl ?_
    simp only [spill, Micro.step, Nat.mod_one]
    change some ((⟨s.reg, v.mem.write (s.reg 4+16) 8 [s.reg 1], pos (a+10)⟩ : State),
      Prologue.store (pos (a+5)) (s.reg 4+16)) = _
    rw [eq]; rfl
  have three : Scan.step bmi1 (u 2) w = some (z, [quiet (pos (a+10))]) :=
    Scan.atOffset bmi1 h.x h.cmp hw rfl rfl
  have four : Scan.step bmi1 (u 3) z =
      some (checked s (pos (a+19)) (u 2), [quiet (pos (a+13))]) := by
    refine Scan.atOffset bmi1 h.x h.branch (s := z) (base := base) hw rfl ?_
    change some ((⟨z.reg, z.mem, if W.ofBool (decide (W.ofBool (decide
      (s.reg 6 - s.reg 1 = 0)) = 0)) = 0 then pos (a+19) else pos (a+19) + disp⟩ : State),
      quiet (pos (a+13))) = _
    rw [eq, BitVec.sub_self]; rfl
  rw [Scan.run, one]
  simp only [bind, Option.bind, Scan.run, two, three, four, pure]
  rfl

private def reserve (size : W) :=
  let x := E.sub (.reg 4) (.c size)
  (4, x) :: X86.subFlags 64 (.reg 4) (.c size) (.c 0) x

private theorem subWide : Scan.Decodes Dot.image 0 4 (regs (reserve 72)) := by decide +kernel
private theorem movRight : Scan.Decodes Dot.image 4 3 (regs [(0,.reg 2)]) := by decide +kernel
private theorem movCount : Scan.Decodes Dot.image 7 3 (regs [(2,.reg 6)]) := by decide +kernel
private theorem subNarrow : Scan.Decodes Pcl.Dot.image 0 4 (regs (reserve 24)) := by decide +kernel

def startEvents (wide : Bool) (base sp : W) :=
  if wide then [quiet base, quiet (base+4), quiet (base+7)] ++ events base sp 10
  else [quiet base] ++ events base sp 4

structure Post (wide : Bool) (base sp : W) (s t : State) : Prop where
  pc : t.rip = base + (if wide then 0x1d else 0x17)
  stack : t.reg 4 = sp
  left : t.reg 7 = s.reg 7
  right : t.reg (if wide then 0 else 2) = s.reg 2
  count : t.reg 6 = s.reg 6
  arg : wide = true → t.reg 2 = s.reg 6
  memory : t.mem = saved s.mem sp (s.reg 6)
  kept : ∀ r : Loc, r ∉ [0,2,4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

def Entry (wide : Bool) (I : Image) (size : W) : Prop :=
  ∀ (bmi1 : Bool) (base : W) (s : State) (u : Choices), I.In base s.mem →
    s.rip = base → Room I base (s.reg 4 - size) → s.reg 1 = s.reg 6 →
    ∃ t, Scan.run bmi1 (if wide then 7 else 5) u s =
      some (t, startEvents wide base (s.reg 4 - size)) ∧ Post wide base (s.reg 4 - size) s t

theorem avx2 : Entry true Dot.image 72 := by
  intro bmi1 b s u hm pc safe eq
  let v := update s (b+4) (u 0) (reserve 72) []
  let w := update v (b+7) (u 1) [(0,.reg 2)] []
  let z := update w (b+10) (u 2) [(2,.reg 6)] []
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet b]) := by
    refine Scan.atOffset bmi1 rfl subWide hm (by rw [pc]; exact (BitVec.add_zero _).symm) ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v = some (w,[quiet (b+4)]) :=
    Scan.atOffset bmi1 rfl movRight (base := b) hm rfl rfl
  have three : Scan.step bmi1 (u 2) w = some (z,[quiet (b+7)]) :=
    Scan.atOffset bmi1 rfl movCount (base := b) hm rfl rfl
  have first : Scan.run bmi1 3 u s = some (z,[quiet b,quiet (b+4),quiet (b+7)]) := by
    rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, three, pure]
    rfl
  have last := guard bmi1 avxLayout z (fun j => u (j+3)) (base := b) hm rfl safe eq
  refine ⟨_, Scan.append first last, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h0,h2,h4,cf,ofl,zf,sf⟩ := hr
  simp only [checked, z, w, v, update, reserve, compareLengths, X86.subFlags, X86.zs,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, setAll,
    h0, h2, h4, cf, ofl, zf, sf, ite_false]

theorem pclmul : Entry false Pcl.Dot.image 24 := by
  intro bmi1 b s u hm pc safe eq
  let v := update s (b+4) (u 0) (reserve 24) []
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet b]) := by
    refine Scan.atOffset bmi1 rfl subNarrow hm (by rw [pc]; exact (BitVec.add_zero _).symm) ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have last := guard bmi1 pclLayout v (fun j => u (j+1)) (base := b) hm rfl safe eq
  refine ⟨_, Scan.cons one last, rfl, rfl, rfl, rfl, rfl, by simp, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨_,_,h4,cf,ofl,zf,sf⟩ := hr
  simp only [checked, v, update, reserve, compareLengths, X86.subFlags, X86.zs,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, setAll,
    h4, cf, ofl, zf, sf, ite_false]

structure Valid (caller callee : Image) (entry : W → W) (bytes : Nat) (b : W) (s : State) : Prop where
  callerCode : caller.In b s.mem
  calleeCode : callee.In (entry b) s.mem
  pc : s.rip = b+0x6e
  fits : (entry b).toNat + callee.bytes.length ≤ 2^64
  stack : bytes+8 ≤ (s.reg 4).toNat
  apart : Apart (entry b) callee.bytes.length (s.reg 4 - 8 - BitVec.ofNat 64 bytes) (bytes+8)

/-- From the length move in reduce through the unequal-length branch in dot.
The store of the return address and both spills lie in the reserved stack
interval. The code of dot is required only in the original memory. -/
def FromMask (wide : Bool) (caller callee : Image) (entry : W → W) (bytes : Nat) : Prop :=
  ∀ (bmi1 : Bool) (b : W) (s : State) (u : Choices), Valid caller callee entry bytes b s →
    let sp := s.reg 4 - 8 - BitVec.ofNat 64 bytes
    ∃ c t, Scan.run bmi1 (2 + if wide then 7 else 5) u s =
      some (t, DotCall.events b (s.reg 4) ++ startEvents wide (entry b) sp) ∧
      DotCall.Post b (entry b) s c ∧ Post wide (entry b) sp c t ∧
      t.mem.word (s.reg 4-8) 8 0 = b+0x76

private theorem mappedAfterCall {caller callee : Image} {entry : W → W} {bytes : Nat}
    {b : W} {s c : State} (sz : 24 ≤ bytes) (h : Valid caller callee entry bytes b s)
    (cp : DotCall.Post b (entry b) s c) :
    let sp := s.reg 4 - 8 - BitVec.ofNat 64 bytes
    callee.In (entry b) c.mem ∧ Room callee (entry b) sp ∧
    sp.toNat + bytes = (s.reg 4-8).toNat ∧ sp.toNat + bytes + 8 ≤ 2^64 := by
  let sp := s.reg 4 - 8 - BitVec.ofNat 64 bytes
  obtain ⟨_,hd,_,fits,stack,apart⟩ := h
  change Apart (entry b) callee.bytes.length sp (bytes+8) at apart
  have pos : sp.toNat + bytes = (s.reg 4-8).toNat := by
    unfold sp
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (8 : W).toNat = 8 by rfl]
    omega
  have bound : sp.toNat + bytes + 8 ≤ 2^64 := by
    rw [pos, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]
    omega
  have mem : callee.In (entry b) c.mem := by
    intro k v h
    have hk := (List.getElem?_eq_some_iff.mp h).1
    refine (cp.frame _ ?_).trans (hd k v h)
    unfold Apart at apart
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have safe : Room callee (entry b) sp := by
    unfold Apart at apart
    exact ⟨fits, by omega, by unfold Apart; omega⟩
  exact ⟨mem, safe, pos, bound⟩

theorem preserves {caller callee : Image} {entry : W → W} {bytes : Nat}
    {b : W} {s c t : State} {wide : Bool}
    (sz : 24 ≤ bytes) (h : Valid caller callee entry bytes b s)
    (cp : DotCall.Post b (entry b) s c)
    (tp : Post wide (entry b) (s.reg 4-8-BitVec.ofNat 64 bytes) c t) :
    callee.In (entry b) t.mem := by
  obtain ⟨mem,safe,_⟩ := mappedAfterCall sz h cp
  rw [tp.memory]
  exact mapped (mapped mem safe _ (by decide)) safe _ (by decide)

private theorem compose {wide : Bool} {caller callee : Image} {entry : W → W} {bytes : Nat}
    (sz : 24 ≤ bytes) (call : DotCall.Reaches caller entry)
    (start : Entry wide callee (BitVec.ofNat 64 bytes)) :
    FromMask wide caller callee entry bytes := by
  intro bmi1 b s u h sp
  obtain ⟨c, first, cp⟩ := call bmi1 b s u h.callerCode h.pc (by have := h.stack; omega)
  obtain ⟨mem, safe, pos, bound⟩ := mappedAfterCall sz h cp
  change sp.toNat + bytes = (s.reg 4-8).toNat at pos
  change sp.toNat + bytes + 8 ≤ 2^64 at bound
  have room : Room callee (entry b) (c.reg 4 - BitVec.ofNat 64 bytes) := by
    rw [cp.sp]; exact safe
  obtain ⟨t, last, tp⟩ := start bmi1 (entry b) c (fun j => u (j+2)) mem cp.pc room cp.equal
  rw [cp.sp] at last tp
  refine ⟨c, t, Scan.append first last, cp, tp, ?_⟩
  rw [tp.memory]
  change (saved c.mem sp (c.reg 6)).word _ 8 0 = _
  rw [← cp.ret]
  apply Abi.word_congr
  intro i hi _
  unfold saved
  rw [Prologue.write_out, Prologue.write_out]
  all_goals try unfold Within
  all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (8 : W).toNat = 8 by rfl, show (16 : W).toNat = 16 by rfl] <;> omega

theorem mask_avx2 : FromMask true ReducePrefix.image Dot.image Dot.entry 72 :=
  compose (by decide) DotCall.avx2 avx2

theorem mask_pclmul : FromMask false Pcl.ReducePrefix.image Pcl.Dot.image Pcl.Dot.entry 24 :=
  compose (by decide) DotCall.pclmul pclmul

/-- The code and stack assumptions can hold simultaneously with any
length in RCX. The segment does not yet dereference either slice. -/
def Possible (caller callee : Image) (entry : W → W) (bytes : Nat) : Prop :=
  ∀ n : W, ∃ s, Valid caller callee entry bytes 0x100000 s ∧
    s.reg 4 = 0x80000 ∧ s.reg 1 = n ∧ s.reg 7 = 0x20000 ∧ s.reg 2 = 0x40000

private theorem possible {caller callee : Image} {entry : W → W} {bytes : Nat}
    (first : 0x100000 + caller.bytes.length ≤ 2^64)
    (second : (entry 0x100000).toNat + callee.bytes.length ≤ 2^64)
    (disjoint : Apart 0x100000 caller.bytes.length (entry 0x100000) callee.bytes.length)
    (room : bytes+8 ≤ 0x80000)
    (away : Apart (entry 0x100000) callee.bytes.length
      (0x80000 - 8 - BitVec.ofNat 64 bytes) (bytes+8)) : Possible caller callee entry bytes := by
  intro n
  let reg : Loc → W := fun r => if r = 4 then 0x80000 else if r = 1 then n
    else if r = 7 then 0x20000 else 0x40000
  let m : Mem := fun p => if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + caller.bytes.length then
    caller.bytes[(p-0x100000).toNat]?.getD 0 else
    callee.bytes[(p-entry 0x100000).toNat]?.getD 0
  refine ⟨⟨reg, m, 0x100000+0x6e⟩, ⟨?_, ?_, rfl, second, room, away⟩, rfl, rfl, rfl, rfl⟩
  · intro k b h
    have hk := (List.getElem?_eq_some_iff.mp h).1
    change m _ = _
    unfold m
    rw [ite_eq_left, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), h]
    · rfl
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x100000 : W).toNat = 0x100000 by rfl]
      omega
  · intro k b h
    have hk := (List.getElem?_eq_some_iff.mp h).1
    change m _ = _
    unfold m
    rw [ite_eq_right, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), h]
    · rfl
    · unfold Apart at disjoint
      rw [show (0x100000 : W).toNat = 0x100000 by rfl] at disjoint
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

theorem avx2_possible : Possible ReducePrefix.image Dot.image Dot.entry 72 := by
  apply possible <;> (try unfold Apart) <;> decide +kernel

theorem pclmul_possible : Possible Pcl.ReducePrefix.image Pcl.Dot.image Pcl.Dot.entry 24 := by
  apply possible <;> (try unfold Apart) <;> decide +kernel

end Hinoki.DotGuard
