import Hinoki.Libc
import Hinoki.Setup
import Hinoki.ZeroSlices
import Hinoki.Epilogue

/-! Two machine runs separated by a contract for libc. The first run
includes the indirect call. This special case covers all slice contents when every
incoming lane weight is zero. The output bytes must then be unchanged. -/
namespace Hinoki.ZeroKernel
open Isa Isa.Core Machine

structure Entry (base target : W) (scratch : Nat) (s : State) : Prop where
  mapped : Kernel.image.In base s.mem
  pc : s.rip = base
  fits : base.toNat + 372 ≤ 2^64
  stack : scratch + 2088 ≤ (s.reg 4).toNat
  push : 8 ≤ scratch
  ret : (s.reg 4).toNat + 8 ≤ 2^64
  abi : (s.reg 4).toNat % 16 = 8
  code : Apart base 372 (Copy.floor s scratch) (scratch+2088)
  gotFits : base.toNat + 0x1fb370 + 8 ≤ 2^64
  gotSep : Apart (Call.slot base) 8 (Copy.floor s scratch) (scratch+2088)
  resolved : s.mem.word (Call.slot base) 8 0 = target
  nonnull : target ≠ 0
  input : (s.reg 6).toNat + 2048 ≤ 2^64
  src : Apart (s.reg 6) 2048 (Copy.floor s scratch) (scratch+2088)
  slices : (s.reg 2).toNat + 2048 ≤ 2^64
  aligned : (s.reg 2).toNat % 16 = 0
  sep : Apart (s.reg 2) 2048 (Copy.floor s scratch) (scratch+2088)
  output : (s.reg 7).toNat + 2048 ≤ 2^64
  dst : Apart (s.reg 7) 2048 (Copy.floor s scratch) (scratch+2088)
  zero : ∀ i, weight s.mem (s.reg 6) i = 0

structure Result (scratch : Nat) (s t : State) : Prop where
  pc : t.rip = s.mem.word (s.reg 4) 8 0
  sp : t.reg 4 = s.reg 4 + 8
  saved : ∀ l, l ∈ calleeSaved → t.reg l = s.reg l
  output : ∀ a, Within a (s.reg 7) 2048 → t.mem a = s.mem a
  frame : ∀ a, ¬ Within a (Copy.floor s scratch) (scratch+2088) → t.mem a = s.mem a

def afterEvents (base : W) (s w : State) :=
  (Setup.events base ++ ZeroSlices.events base (s.reg 4 - 2088) (s.reg 2) 128) ++
    Epilogue.events base (s.reg 4 - 2088) w.mem

variable {s v w : State} {base target : W} {scratch : Nat}

private theorem substack (h : Entry base target scratch s) {p : W} {n : Nat}
    (sep : Apart p n (Copy.floor s scratch) (scratch+2088)) :
    Apart p n (s.reg 4 - 2088) 2088 := by
  rw [Apart, Copy.floor_nat h.stack] at sep
  rw [Apart, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]
  have := h.stack
  omega

private theorem after (h : Entry base target scratch s) (p : Prologue.Post s v base)
    (c : Copy.Post base scratch v w) (u : Choices) :
    ∃ t, runM X86.fetch .standard 312332 u w = some (t, afterEvents base s w) ∧ Result scratch s t := by
  have st := h.stack
  have sp := c.sp.trans p.sp
  have slices := (c.saved 3 (by decide)).trans p.rbx
  have mapped : Kernel.image.In base w.mem := by
    intro k b hk
    refine (Copy.outside p c st _ ?_).trans (h.mapped k b hk)
    have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [Kernel.layout.1] at lt
    have sep := h.code
    have fits := h.fits
    unfold Apart at sep
    rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨a, setup, head⟩ := Setup.correct w u base mapped c.pc
  have asp := (head.frame 4 (by decide) (by decide)).trans sp
  have src := (head.frame 3 (by decide) (by decide)).trans slices
  obtain ⟨b, rows, exit, keep⟩ := ZeroSlices.suffix 128 a (fun j => u (j+5)) base
    (by rw [head.mem]; exact mapped) head.pc h.fits
    (by rw [asp, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]; omega)
    (by rw [asp]; have hs := substack h h.code; unfold Apart at *; omega)
    (by rw [src]; exact h.aligned) (by rw [src]; exact h.slices) (by decide) head.index
    (by intro j; rw [head.mem, head.frame 4 (by decide) (by decide),
        Copy.source p c (by omega) h.input (substack h h.src), h.zero])
  rw [asp, src] at rows
  have bsp := keep.sp.trans asp
  have mem := keep.mem.trans head.mem
  obtain ⟨t, last, post⟩ := Epilogue.correct b (fun j => u (j+312325)) base
    (by rw [mem]; exact mapped) exit
  rw [mem, bsp] at last
  have saved := Copy.savedWord p c st h.ret
  obtain ⟨pc, rsp, reg⟩ := post.restore (entry := s) bsp
    (by rw [mem]; exact (saved 40 (by decide)).trans p.savedBX)
    (by rw [mem]; exact (saved 32 (by decide)).trans p.saved12)
    (by rw [mem]; exact (saved 24 (by decide)).trans p.saved13)
    (by rw [mem]; exact (saved 16 (by decide)).trans p.saved14)
    (by rw [mem]; exact (saved 8 (by decide)).trans p.saved15)
    (by rw [mem]; exact Copy.returnWord p c st h.ret)
    (by rw [keep.bp, head.frame 5 (by decide) (by decide), c.saved 5 (by decide), p.registers 5 (by decide)])
    (by rw [keep.mx, head.frame .mxcsr (by decide) (by decide), c.saved .mxcsr (by decide),
      p.registers .mxcsr (by decide)])
  have frame : ∀ x, ¬ Within x (Copy.floor s scratch) (scratch+2088) → t.mem x = s.mem x := by
    rw [post.mem, mem]; exact Copy.outside p c st
  refine ⟨t, Link.runM_append (Link.runM_append setup rows) last, pc, rsp, reg, ?_, frame⟩
  intro x hx
  apply frame
  have sep := h.dst
  unfold Apart at sep
  unfold Within at *
  omega

def beforeEvents (base target : W) (s : State) :=
  Prologue.events base (s.reg 4) ++ Call.events base (s.reg 4 - 2088) target

private theorem arguments (h : Entry base target scratch s) (p : Prologue.Post s v base)
    {c : State} (call : Call.Post base target v c) : Libc.Args target scratch c := by
  have st := h.stack
  have push := h.push
  have abi := h.abi
  have sep := substack h h.src
  have ptr : c.reg 7 = s.reg 4 - 2088 := by rw [call.regs 7 (by decide), p.dst, p.sp]
  have sp : (c.reg 4).toNat = (s.reg 4).toNat - 2096 := by
    rw [call.sp, p.sp, BitVec.toNat_sub, BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl,
      show (2088 : W).toNat = 2088 by rfl]; omega
  refine ⟨call.pc, (call.regs 2 (by decide)).trans p.count, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp]; omega
  · rw [sp]; omega
  · rw [ptr, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]; omega
  · rw [call.regs 6 (by decide), p.src]; exact h.input
  · rw [ptr, call.regs 6 (by decide), p.src]
    unfold Apart at *
    omega
  · rw [call.regs 7 (by decide), p.dst, call.sp, BitVec.sub_add_cancel]

private theorem resolved (h : Entry base target scratch s) (p : Prologue.Post s v base) :
    v.mem.word (Call.slot base) 8 0 = target := by
  refine Eq.trans ?_ h.resolved
  have st := h.stack
  have got := h.gotFits
  have sep := substack h h.gotSep
  rw [Apart, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl] at sep
  have fits : (Call.slot base).toNat + 8 ≤ 2^64 := by
    rw [Call.slot, BitVec.toNat_add, show (0x1fb370 : W).toNat = 0x1fb370 by rfl]; omega
  apply Abi.word_congr
  intro j hj _
  apply p.frame
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub,
    show (40 : W).toNat = 40 by rfl]
  omega

/-- The caller executes the indirect call. Only the interval from the
resolved target through libc's return is covered by an external contract. -/
theorem correct (h : Entry base target scratch s) (u : Choices) :
    ∃ v c, Indirect.run 11 u s = some (c, beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Indirect.run 312332 u' w =
          some (t, afterEvents base s w) ∧ Result scratch s t := by
  have st := h.stack
  have push := h.push
  obtain ⟨v, run, p⟩ := Prologue.correct s u base h.mapped h.pc h.fits (by omega) (substack h h.code)
  obtain ⟨c, step, call⟩ := Call.correct v (u 10) base target p.mapped p.pc (resolved h p)
    (by rw [p.sp, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]; omega)
  have args := arguments h p call
  refine ⟨v, c, Indirect.append (k := 1) run ?_, p, call, args, Libc.possible args, ?_⟩
  · rw [p.sp] at step
    rw [Indirect.run]
    simp only [Nat.zero_add, step, bind, Option.bind, Indirect.run, pure, List.append_nil]
  · intro w ret u'
    obtain ⟨t, tailRun, result⟩ := after h p (Libc.compose p call ret push st h.src h.input) u'
    exact ⟨t, Indirect.lift tailRun, result⟩

/-- A concrete consistent memory layout in the model. In particular the zero
source contents do not force any part of the executable to be zero. -/
theorem possible : ∃ s, Entry 0x10000 0x50000 4096 s := by
  let reg : Loc → W := fun r =>
    if r = 4 then 0x80008 else if r = 6 then 0x20000 else if r = 7 then 0x30000 else 0x40000
  let m : Mem := fun a => if a.toNat < 0x20000 then
    Kernel.image.bytes[(a-0x10000).toNat]?.getD 0 else if a.toNat = 0x20b372 then 5 else 0
  refine ⟨⟨reg, m, 0x10000⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k b hb
    have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hb).1
    rw [Kernel.layout.1] at lt
    have below : ((0x10000 : W) + BitVec.ofNat 64 k).toNat < 0x20000 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x10000 : W).toNat = 65536 by rfl]; omega
    change m _ = _
    unfold m
    rw [ite_eq_left below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hb]; rfl
  all_goals try unfold Apart
  all_goals decide +revert

end Hinoki.ZeroKernel
