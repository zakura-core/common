import Hinoki.Entry
import Hinoki.Slices

/-! Callable AVX2 accumulate_shifted, from the first push through RET.
This general statement uses the array present at entry. LinkedBasis
specializes it to the certified, read-only object in the executable. -/
namespace Hinoki.AccumulateShifted
open Isa Isa.Core Machine Spec.TracePacking

def basis (base : W) := base - 0x26eca0

structure Valid (base target : W) (scratch : Nat) (s : State) : Prop
    extends Entry.Valid base target scratch s where
  basisBefore : 0x26eca0 ≤ base.toNat
  basisAligned : (basis base).toNat % 16 = 0
  basisStack : Apart (basis base) 2048 (Copy.floor s scratch) (scratch+2088)
  basisOut : Apart (basis base) 2048 (s.reg 7) 2048
  slicesOut : Apart (s.reg 2) 2048 (s.reg 7) 2048
  weightsOut : Apart (s.reg 6) 2048 (s.reg 7) 2048
  codeOut : Apart base 372 (s.reg 7) 2048
  gotOut : Apart (Call.slot base) 8 (s.reg 7) 2048
  returnOut : Apart (s.reg 4) 8 (s.reg 7) 2048

def initial (s : State) : Rows := ⟨view s.mem (s.reg 6), view s.mem (s.reg 7)⟩

def body (base : W) (s : State) :=
  Slices.trace base (s.reg 4 - 2088) (s.reg 7) (basis base) (s.reg 2)
    (view s.mem (basis base)) (view s.mem (s.reg 2)) 128 (initial s)

def afterEvents (base : W) (s w : State) :=
  (Setup.events base ++ body base s) ++ Epilogue.events base (s.reg 4 - 2088) w.mem

structure Result (base : W) (scratch : Nat) (s t : State) : Prop where
  pc : t.rip = s.mem.word (s.reg 4) 8 0
  sp : t.reg 4 = s.reg 4 + 8
  saved : ∀ l, l ∈ calleeSaved → t.reg l = s.reg l
  output : view t.mem (s.reg 7) =
    accumulate (view s.mem (s.reg 7)) (view s.mem (s.reg 6))
      (view s.mem (basis base)) (view s.mem (s.reg 2))
  frame : ∀ a, ¬ Within a (Copy.floor s scratch) (scratch+2088) →
    ¬ Within a (s.reg 7) 2048 → t.mem a = s.mem a

variable {base target : W} {scratch : Nat} {s v w a b : State}

private theorem outsideCopy (h : Valid base target scratch s)
    (p : Prologue.Post s v base) (c : Copy.Post base scratch v w)
    {q : W} (fits : q.toNat + 2048 ≤ 2^64)
    (sep : Apart q 2048 (Copy.floor s scratch) (scratch+2088)) :
    view w.mem q = view s.mem q := by
  apply view_frame fits
  intro x hx
  apply Copy.outside p c h.stack
  unfold Apart at sep
  unfold Within at *
  omega

private theorem codeAfter (h : Valid base target scratch s)
    (p : Prologue.Post s v base) (c : Copy.Post base scratch v w) :
    Kernel.image.In base w.mem := by
  have st := h.stack
  intro k d hk
  refine (Copy.outside p c st _ ?_).trans (h.mapped k d hk)
  have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hk).1
  rw [Kernel.layout.1] at lt
  have sep := h.code
  have fit := h.fits
  unfold Apart at sep
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem ready (h : Valid base target scratch s)
    (p : Prologue.Post s v base) (c : Copy.Post base scratch v w)
    (head : Setup.Post base w a) :
    Layout base a ∧ a.reg 4 = s.reg 4 - 2088 ∧ a.reg 14 = s.reg 7 ∧
    a.reg 3 = s.reg 2 ∧ a.reg 1 = basis base ∧
    buffers a = initial s ∧ view a.mem (basis base) = view s.mem (basis base) ∧
    view a.mem (s.reg 2) = view s.mem (s.reg 2) := by
  have sp := (head.frame 4 (by decide) (by decide)).trans (c.sp.trans p.sp)
  have out := (head.frame 14 (by decide) (by decide)).trans ((c.saved 14 (by decide)).trans p.r14)
  have src := (head.frame 3 (by decide) (by decide)).trans ((c.saved 3 (by decide)).trans p.rbx)
  have ptr : a.reg 1 = basis base := head.basis
  have st := h.stack
  have fits : (basis base).toNat + 2048 ≤ 2^64 := by
    have := h.basisBefore
    rw [basis, BitVec.toNat_sub, show (0x26eca0 : W).toNat = 0x26eca0 by rfl]; omega
  have away {q : W} {n : Nat} (sep : Apart q n (Copy.floor s scratch) (scratch+2088)) :
      Apart q n (a.reg 4) 2048 := by
    rw [sp]
    have sub := Entry.substack h.toValid sep
    unfold Apart at *
    omega
  refine ⟨⟨⟨by rw [head.mem]; exact codeAfter h p c, h.fits, by rw [out]; exact h.output,
    by rw [out]; exact h.codeOut⟩, ?_, away h.code, ?_, ?_, ?_, head.low⟩,
    sp, out, src, ptr, ?_, ?_, ?_⟩
  · rw [sp, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]; omega
  · rw [out]; exact Or.symm (away h.dst)
  · rw [ptr]; exact ⟨fits, h.basisAligned, away h.basisStack, by rw [out]; exact h.basisOut⟩
  · rw [src]; exact ⟨h.slices, h.aligned, away h.sep, by rw [out]; exact h.slicesOut⟩
  · have copied : view w.mem (w.reg 4) = view s.mem (s.reg 6) :=
      funext (Copy.source p c (by omega) h.input (Entry.substack h.toValid h.src))
    rw [buffers, head.mem, head.frame 4 (by decide) (by decide), out,
      copied, outsideCopy h p c h.output h.dst]; rfl
  · rw [head.mem]; exact outsideCopy h p c fits h.basisStack
  · rw [head.mem]; exact outsideCopy h p c h.slices h.sep

/-- The saved registers and the return address sit above the private weights.
The callee may also write the output array, which must miss both regions. -/
private theorem above (h : Valid base target scratch s) (head : Setup.Post base w a)
    (asp : a.reg 4 = s.reg 4 - 2088) (out : a.reg 14 = s.reg 7)
    (keep : Stable base a b) (k : Nat) (hk : k ≤ 40) :
    b.mem.word (s.reg 4 - BitVec.ofNat 64 k) 8 0 =
      w.mem.word (s.reg 4 - BitVec.ofNat 64 k) 8 0 := by
  rw [← head.mem]
  apply Abi.word_congr
  intro j hj _
  have st := h.stack
  have ret := h.ret
  have atByte : (s.reg 4 - BitVec.ofNat 64 k + BitVec.ofNat 64 (8*0+j)).toNat =
      (s.reg 4).toNat - k + j := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  apply keep.frame
  · rw [asp, Within, atByte, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]
    omega
  · have dst := h.dst
    have retOut := h.returnOut
    rw [Apart, Copy.floor_nat st] at dst
    unfold Apart at retOut
    rw [out, Within, atByte]
    omega

private theorem reloads {sp : W} (same : ∀ k : Nat, k ≤ 40 →
    b.mem.word (sp - BitVec.ofNat 64 k) 8 0 = w.mem.word (sp - BitVec.ofNat 64 k) 8 0) :
    Epilogue.events base (sp - 2088) b.mem = Epilogue.events base (sp - 2088) w.mem := by
  unfold Epilogue.events Epilogue.reload
  rw [show sp - 2088 + 0x800 = sp - BitVec.ofNat 64 40 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl,
    show sp - 2088 + 0x808 = sp - BitVec.ofNat 64 32 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl,
    show sp - 2088 + 0x810 = sp - BitVec.ofNat 64 24 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl,
    show sp - 2088 + 0x818 = sp - BitVec.ofNat 64 16 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl,
    show sp - 2088 + 0x820 = sp - BitVec.ofNat 64 8 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl,
    same 40 (by decide), same 32 (by decide), same 24 (by decide),
    same 16 (by decide), same 8 (by decide)]

set_option maxRecDepth 4096 in
private theorem after (bmi1 : Bool) (h : Valid base target scratch s)
    (p : Prologue.Post s v base) (c : Copy.Post base scratch v w) (u : Choices) :
    ∃ t, Scan.run bmi1 (5 + (body base s).length + 7) u w =
      some (t, afterEvents base s w) ∧ Result base scratch s t := by
  obtain ⟨a, setup, head⟩ := OuterScan.setup bmi1 w u base (codeAfter h p c) c.pc
  obtain ⟨l, asp, out, src, ptr, initialEq, dualEq, slicesEq⟩ := ready h p c head
  have bodyEq : Slices.events base a = body base s := by
    rw [Slices.events, asp, out, ptr, src, dualEq, slicesEq, initialEq]; rfl
  obtain ⟨b, rows, done⟩ := Slices.correct bmi1 a (fun j => u (j+5)) base l head.pc head.index
  rw [bodyEq] at rows
  have keep := done.stable
  have bsp := keep.sp.trans asp
  have bout := keep.values.trans out
  obtain ⟨t, last, post⟩ := OuterScan.exit bmi1 b
    (fun j => u (j+(5+(body base s).length))) base keep.code done.pc
  have same := above h head asp out keep
  rw [bsp, reloads same] at last
  have saved (k : Nat) (hk : k ≤ 40) :=
    (same k hk).trans (Copy.savedWord p c h.stack h.ret k hk)
  have ret := same 0 (by decide)
  rw [show s.reg 4 - BitVec.ofNat 64 0 = s.reg 4 from BitVec.sub_zero _] at ret
  obtain ⟨pc, rsp, reg⟩ := post.restore (entry := s) bsp
    ((saved 40 (by decide)).trans p.savedBX)
    ((saved 32 (by decide)).trans p.saved12)
    ((saved 24 (by decide)).trans p.saved13)
    ((saved 16 (by decide)).trans p.saved14)
    ((saved 8 (by decide)).trans p.saved15)
    (ret.trans (Copy.returnWord p c h.stack h.ret))
    (by rw [keep.bp, head.frame 5 (by decide) (by decide), c.saved 5 (by decide), p.registers 5 (by decide)])
    (by rw [keep.mx, head.frame .mxcsr (by decide) (by decide), c.saved .mxcsr (by decide),
      p.registers .mxcsr (by decide)])
  refine ⟨t, Scan.append (Scan.append setup rows) last, pc, rsp, reg, ?_, ?_⟩
  · have res := congrArg Rows.values done.result
    rw [ptr, src, dualEq, slicesEq, initialEq] at res
    change view b.mem (b.reg 14) = _ at res
    rw [bout] at res
    rw [post.mem]
    exact res
  · intro x ns no
    rw [post.mem, keep.frame x _ (by rw [out]; exact no), head.mem]
    · exact Copy.outside p c h.stack x ns
    · have st := h.stack
      rw [Within, Copy.floor_nat st] at ns
      rw [asp, Within, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]
      omega

/-- Both CPU interpretations execute the same bytes. The only external step
is from the resolved memcpy target to its return. -/
theorem correct (bmi1 : Bool) (h : Valid base target scratch s) (u : Choices) :
    ∃ v c, Scan.run bmi1 11 u s = some (c, Entry.beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (body base s).length + 7) u' w =
          some (t, afterEvents base s w) ∧ Result base scratch s t := by
  obtain ⟨v, c, run, p, call, args, possible, copied⟩ := Entry.correct bmi1 h.toValid u
  exact ⟨v, c, run, p, call, args, possible, fun w ret u' => after bmi1 h p (copied w ret) u'⟩

/-- One consistent layout where the first coordinate receives 1 × 1. -/
theorem possible : ∃ s, Valid 0x400000 0x50000 4096 s ∧
    weight s.mem (s.reg 6) 0 = 1 ∧ weight s.mem (s.reg 2) 0 = 1 ∧
    weight s.mem (basis 0x400000) 0 = 1 := by
  let reg : Loc → W := fun r =>
    if r = 4 then 0x80008 else if r = 6 then 0x20000 else if r = 7 then 0x30000 else 0x40000
  let m : Mem := fun a => if 0x400000 ≤ a.toNat ∧ a.toNat < 0x410000 then
    Kernel.image.bytes[(a-0x400000).toNat]?.getD 0 else if a.toNat = 0x4889c2 then 5 else
    if a.toNat = 0x20000 ∨ a.toNat = 0x40000 ∨ a.toNat = 0x191360 then 1 else 0
  refine ⟨⟨reg, m, 0x400000⟩, ?_, ?_, ?_, ?_⟩
  constructor
  constructor
  · intro k b hb
    have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hb).1
    rw [Kernel.layout.1] at lt
    have below : 0x400000 ≤ ((0x400000 : W) + BitVec.ofNat 64 k).toNat ∧
        ((0x400000 : W) + BitVec.ofNat 64 k).toNat < 0x410000 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x400000 : W).toNat = 4194304 by rfl]; omega
    change m _ = _
    unfold m
    rw [ite_eq_left below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hb]; rfl
  all_goals try unfold Apart
  all_goals decide +revert

end Hinoki.AccumulateShifted
