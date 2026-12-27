import Hinoki.CopyReturn
import Hinoki.Ordinary

/-! Enter the linked kernel with arbitrary weights. The prologue executes
ten instructions. CALL then reads the GOT and pushes a return address,
giving two events for the eleventh instruction. The next proof boundary
is the contract for the resolved libc routine. -/
namespace Hinoki.Entry
open Isa Isa.Core Machine

structure Valid (base target : W) (scratch : Nat) (s : State) : Prop where
  mapped : Kernel.image.In base s.mem
  pc : s.rip = base
  fits : base.toNat + 372 ≤ 2^64
  stack : scratch + 2088 ≤ (s.reg 4).toNat
  push : 8 ≤ scratch
  ret : (s.reg 4).toNat + 8 ≤ 2^64
  abi : (s.reg 4).toNat % 16 = 8
  code : Apart base 372 (Copy.floor s scratch) (scratch+2088)
  gotFits : base.toNat + 0x20dda8 + 8 ≤ 2^64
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

variable {s v : State} {base target : W} {scratch : Nat}

def beforeEvents (base target : W) (s : State) :=
  Prologue.events base (s.reg 4) ++ Call.events base (s.reg 4 - 2088) target

theorem substack (h : Valid base target scratch s) {p : W} {n : Nat}
    (sep : Apart p n (Copy.floor s scratch) (scratch+2088)) :
    Apart p n (s.reg 4 - 2088) 2088 := by
  rw [Apart, Copy.floor_nat h.stack] at sep
  rw [Apart, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]
  have := h.stack
  omega

theorem arguments (h : Valid base target scratch s) (p : Prologue.Post s v base)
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

theorem resolved (h : Valid base target scratch s) (p : Prologue.Post s v base) :
    v.mem.word (Call.slot base) 8 0 = target := by
  refine Eq.trans ?_ h.resolved
  have st := h.stack
  have got := h.gotFits
  have sep := substack h h.gotSep
  rw [Apart, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl] at sep
  have fits : (Call.slot base).toNat + 8 ≤ 2^64 := by
    rw [Call.slot, BitVec.toNat_add, show (0x20dda8 : W).toNat = 0x20dda8 by rfl]; omega
  apply Abi.word_congr
  intro j hj _
  apply p.frame
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub,
    show (40 : W).toNat = 40 by rfl]
  omega

private theorem pushBounds (st : scratch + 2088 ≤ (s.reg 4).toNat)
    (n : Nat) (lo : 8 ≤ n) (hi : n ≤ 40) :
    let floor := Copy.floor s scratch
    let dst := s.reg 4 - BitVec.ofNat 64 n
    floor.toNat ≤ dst.toNat ∧ dst.toNat + 8 ≤ floor.toNat + (scratch+2088) ∧
      floor.toNat + (scratch+2088) ≤ 2^64 := by
  dsimp only
  rw [Copy.floor_nat st, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem pushPlain (h : Valid base target scratch s) (k n : Nat)
    (ok : Ordinary.ordinary (BitVec.ofNat 64 k)) (lo : 8 ≤ n) (hi : n ≤ 40) :
    Scan.Plain Kernel.image base
      (Prologue.store (base + BitVec.ofNat 64 k) (s.reg 4 - BitVec.ofNat 64 n)) := by
  obtain ⟨b,hb,ne⟩ := (Option.any_eq_true _ _).mp ok
  have len : Kernel.image.bytes.length = 372 := Kernel.layout.1
  have mapped : Kernel.image.At (fun _ => True) base := ⟨by rw [len]; exact h.fits, trivial⟩
  refine ⟨⟨_, b, ?_, hb, bne_iff_ne.mp ne⟩, Link.misses_of mapped (.inr (.inr
    ⟨Copy.floor s scratch, scratch+2088, by rw [len]; exact h.code,
      pushBounds h.stack n lo hi⟩))⟩
  simp only [Prologue.store, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem plain (h : Valid base target scratch s) :
    ∀ e ∈ Prologue.events base (s.reg 4), Scan.Plain Kernel.image base e := by
  simp only [Prologue.events, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  have first := pushPlain h 0 8 (by decide +kernel) (by decide) (by decide)
  rw [BitVec.add_zero] at first
  refine ⟨first, pushPlain h 2 16 ?_ ?_ ?_, pushPlain h 4 24 ?_ ?_ ?_,
    pushPlain h 6 32 ?_ ?_ ?_, pushPlain h 8 40 ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try apply Ordinary.silent
  all_goals decide +kernel

theorem correct (bmi1 : Bool) (h : Valid base target scratch s) (u : Choices) :
    ∃ v c, Scan.run bmi1 11 u s = some (c, beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → Copy.Post base scratch v w := by
  have st := h.stack
  have push := h.push
  obtain ⟨v, run, p⟩ := Prologue.correct s u base h.mapped h.pc h.fits (by omega) (substack h h.code)
  obtain ⟨c, step, call⟩ := Call.correct v (u 10) base target p.mapped p.pc (resolved h p)
    (by rw [p.sp, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]; omega)
  have args := arguments h p call
  have first := Scan.lift bmi1 h.mapped run (plain h)
  refine ⟨v, c, Scan.append (k := 1) first ?_, p, call, args, Libc.possible args,
    fun _ ret => CopyReturn.compose p call ret push st h.src h.input⟩
  have opcode : v.mem v.rip = 0xff := by
    rw [p.pc]
    exact p.mapped 0x1e 0xff rfl
  rw [p.sp] at step
  rw [Scan.run, Scan.step, ite_eq_right (by simp [opcode])]
  simp only [Nat.zero_add, step, bind, Option.bind, Scan.run, pure, List.append_nil]

end Hinoki.Entry
