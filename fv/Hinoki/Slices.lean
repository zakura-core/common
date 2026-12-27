import Hinoki.OuterScan
import Hinoki.Visit

/-! The outer loop enters at the first slice load and exits at the epilogue.
Each row uses the updated weights and values left by the preceding row.
The input slices and dual basis stay fixed throughout. -/
namespace Hinoki.Slices
open Isa Isa.Core Machine Spec.TracePacking

def rowEvents (base sp out dual src : W) (basis input : Row) (i : Index) (r : Rows) :=
  (StartRow.events base (address src i) ++
    Visit.events base sp out dual basis (input i) 128 r) ++ NextRow.events base

def trace (base sp out dual src : W) (basis input : Row) : Nat → Rows → List Event
  | 0, _ => []
  | n+1, r =>
    rowEvents base sp out dual src basis input (lane n) r ++
    trace base sp out dual src basis input n (visit basis (input (lane n)) 128 r)

def events (base : W) (s : State) :=
  trace base (s.reg 4) (s.reg 14) (s.reg 1) (s.reg 3)
    (view s.mem (s.reg 1)) (view s.mem (s.reg 3)) 128 (buffers s)

private theorem sameBuffers {base : W} {s t : State} (h : Stable base s t)
    (mem : t.mem = s.mem) : buffers t = buffers s := by
  rw [buffers, mem, h.sp, h.values]; rfl

private theorem started {base : W} {s t : State} (l : Layout base s)
    (p : StartRow.Post base s t) : Stable base s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [p.mem]; exact l.safe.code, by rw [p.mem]; intros; rfl⟩
  all_goals exact p.frame _ (by decide) (by decide)

private theorem advanced {base : W} {s t : State}
    (code : Kernel.image.In base s.mem) (mem : t.mem = s.mem)
    (reg : ∀ r : Loc, r ∉ [0,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r) :
    Stable base s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [mem]; exact code, by rw [mem]; intros; rfl⟩
  all_goals exact reg _ (by decide)

private structure Step (base : W) (s t : State) (i : Index) : Prop where
  stable : Stable base s t
  pc : t.rip = NextRow.exitPC base i
  index : t.reg 0 = BitVec.ofNat 64 (16*(i.val+1))
  result : buffers t = visit (view s.mem (s.reg 1)) (view s.mem (s.reg 3) i) 128 (buffers s)

private theorem one (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Index)
    (l : Layout base s) (pc : s.rip = base + 0x50)
    (idx : s.reg 0 = BitVec.ofNat 64 (16*i.val)) :
    Scan.Runs bmi1 s u (rowEvents base (s.reg 4) (s.reg 14) (s.reg 1) (s.reg 3)
      (view s.mem (s.reg 1)) (view s.mem (s.reg 3)) i (buffers s)) (Step base s · i) := by
  have ptr : StartRow.pointer s = address (s.reg 3) i := by rw [StartRow.pointer, idx]; rfl
  have aligned : (StartRow.pointer s).toNat % 16 = 0 := by
    rw [ptr, address_nat l.slices.fits]
    have := l.slices.aligned
    omega
  obtain ⟨a, start, first⟩ := OuterScan.start bmi1 s u base l.safe.code pc aligned
  have sa := started l first
  have slice : Product.slice a = view s.mem (s.reg 3) i := by
    rw [Product.slice, first.high, first.low, ptr]; rfl
  obtain ⟨b, body, mid⟩ := Visit.correct bmi1 a (fun j => u (j+5)) base
    (sa.layout l) first.pc first.index first.cross
  rw [ptr] at start
  rw [sa.sp, sa.values, sa.basis, first.mem, slice, sameBuffers sa first.mem] at body
  let inner := Visit.events base (s.reg 4) (s.reg 14) (s.reg 1) (view s.mem (s.reg 1))
    (view s.mem (s.reg 3) i) 128 (buffers s)
  obtain ⟨t, last, exit, mem, next, regs⟩ := OuterScan.next bmi1 b
    (fun j => u (j+(5+inner.length))) base i mid.stable.code mid.pc
    (by rw [mid.outer, first.frame 0 (by decide) (by decide), idx])
  have bt := advanced mid.stable.code mem regs
  refine ⟨t, ?_, (sa.trans mid.stable).trans bt, exit, next, ?_⟩
  · rw [rowEvents, List.length_append, List.length_append]
    exact Scan.append (Scan.append start body) last
  · rw [sameBuffers bt mem, mid.result, sa.basis, first.mem, slice, sameBuffers sa first.mem]

structure Post (base : W) (s t : State) : Prop where
  stable : Stable base s t
  pc : t.rip = base + 0x163
  result : buffers t = slices (view s.mem (s.reg 1)) (view s.mem (s.reg 3)) 128 (buffers s)

/-- With no slices left, the final counter check has already branched to
the epilogue. Otherwise the byte offset in RAX points at slice 128 - n. -/
private theorem suffix (bmi1 : Bool) (n : Nat) (s : State) (u : Choices) (base : W)
    (l : Layout base s) (count : n ≤ 128)
    (pc : s.rip = if n = 0 then base + 0x163 else base + 0x50)
    (idx : s.reg 0 = BitVec.ofNat 64 (16*(128-n))) :
    Scan.Runs bmi1 s u (trace base (s.reg 4) (s.reg 14) (s.reg 1) (s.reg 3)
      (view s.mem (s.reg 1)) (view s.mem (s.reg 3)) n (buffers s)) (fun t =>
      Stable base s t ∧ t.rip = base + 0x163 ∧
      buffers t = slices (view s.mem (s.reg 1)) (view s.mem (s.reg 3)) n (buffers s)) := by
  induction n generalizing s u with
  | zero =>
    exact ⟨s, rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,l.safe.code,fun _ _ _ => rfl⟩, pc, rfl⟩
  | succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero _)] at pc
    obtain ⟨v, run, p⟩ := one bmi1 s u base (lane n) l pc idx
    have next : (lane n).val + 1 = 128-n := by simp only [lane]; omega
    have ip : v.rip = if n = 0 then base + 0x163 else base + 0x50 := by
      rw [p.pc, NextRow.exitPC, next]
      simp only [show 128-n = 128 ↔ n = 0 by omega]
    let row := rowEvents base (s.reg 4) (s.reg 14) (s.reg 1) (s.reg 3)
      (view s.mem (s.reg 1)) (view s.mem (s.reg 3)) (lane n) (buffers s)
    obtain ⟨t, rest, stable, exit, result⟩ := ih v (fun j => u (j+row.length))
      (p.stable.layout l) (by omega) ip (by rw [p.index, next])
    rw [p.stable.sp, p.stable.values, p.stable.basis, p.stable.slices,
      p.stable.read l.basis, p.stable.read l.slices, p.result] at rest
    refine ⟨t, ?_, p.stable.trans stable, exit, ?_⟩
    · rw [trace, List.length_append]
      exact Scan.append run rest
    · rw [result, p.stable.basis, p.stable.slices, p.stable.read l.basis,
        p.stable.read l.slices, p.result, slices]

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (l : Layout base s) (pc : s.rip = base + 0x50) (idx : s.reg 0 = 0) :
    Scan.Runs bmi1 s u (events base s) (Post base s) := by
  obtain ⟨t, run, stable, exit, result⟩ := suffix bmi1 128 s u base l (by decide) pc idx
  exact ⟨t, run, stable, exit, result⟩

end Hinoki.Slices
