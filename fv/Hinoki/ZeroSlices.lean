import Hinoki.ZeroRow
import Hinoki.NextRow
import Hinoki.StartRow

/-! Traverse the slices for the case of zero lane weights. The slices
themselves are arbitrary. The trace records every slice read and every
read and write of the working row. -/
namespace Hinoki.ZeroSlices
open Isa Isa.Core Machine

structure Keeps (s t : State) : Prop where
  mem : t.mem = s.mem
  slices : t.reg 3 = s.reg 3
  sp : t.reg 4 = s.reg 4
  bp : t.reg 5 = s.reg 5
  mx : t.reg .mxcsr = s.reg .mxcsr

def rowEvents (base sp p : W) :=
  (StartRow.events base p ++ ZeroRow.events base sp 128) ++ NextRow.events base

theorem row (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x50)
    (fits : base.toNat + 372 ≤ 2^64)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (sep : Apart base 372 (s.reg 4) 2048)
    (aligned : (StartRow.pointer s).toNat % 16 = 0)
    (idx : s.reg 0 = BitVec.ofNat 64 (16*i.val))
    (z : ∀ j, weight s.mem (s.reg 4) j = 0) :
    ∃ t, runM X86.fetch .standard 2440 u s =
      some (t, rowEvents base (s.reg 4) (StartRow.pointer s)) ∧
      t.rip = NextRow.exitPC base i ∧ t.reg 0 = BitVec.ofNat 64 (16*(i.val+1)) ∧ Keeps s t := by
  obtain ⟨v, load, head⟩ := StartRow.correct s u base hm pc aligned
  have sp := head.frame 4 (by decide) (by decide)
  obtain ⟨w, body, endPC, _, same, regs⟩ := ZeroRow.suffix 128 v (fun j => u (j+5)) base
    (by rw [head.mem]; exact hm) head.pc fits (by rw [sp]; exact stack) (by rw [sp]; exact sep)
    (by decide) head.index (by rw [head.mem, sp]; exact fun j _ => z j)
  rw [sp] at body
  obtain ⟨t, step, exit, mem, next, frame⟩ := NextRow.correct w (fun j => u (j+2437)) base i
    (by rw [same, head.mem]; exact hm) endPC
    (by rw [regs 0 (by decide), head.frame 0 (by decide) (by decide), idx])
  refine ⟨t, Link.runM_append (Link.runM_append load body) step, exit, next,
    mem.trans (same.trans head.mem), ?_, ?_, ?_, ?_⟩
  all_goals
    exact (frame _ (by decide)).trans ((regs _ (by decide)).trans (head.frame _ (by decide) (by decide)))

def events (base sp slices : W) : Nat → List Event
  | 0 => []
  | n+1 => rowEvents base sp (slices + BitVec.ofNat 64 (16 * (128-(n+1)))) ++
      events base sp slices n

theorem suffix (n : Nat) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x50)
    (fits : base.toNat + 372 ≤ 2^64)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (sep : Apart base 372 (s.reg 4) 2048)
    (aligned : (s.reg 3).toNat % 16 = 0)
    (slices : (s.reg 3).toNat + 2048 ≤ 2^64)
    (count : 0 < n ∧ n ≤ 128)
    (idx : s.reg 0 = BitVec.ofNat 64 (16*(128-n)))
    (z : ∀ i, weight s.mem (s.reg 4) i = 0) :
    ∃ t, runM X86.fetch .standard (2440*n) u s = some (t, events base (s.reg 4) (s.reg 3) n) ∧
      t.rip = base + 0x163 ∧ Keeps s t := by
  induction n generalizing s u with
  | zero => omega
  | succ n ih =>
    let i : Fin 128 := ⟨128-(n+1), by omega⟩
    have addr : (StartRow.pointer s).toNat % 16 = 0 := by
      rw [StartRow.pointer, idx, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    obtain ⟨v, run, ip, ix, kept⟩ := row s u base i hm pc fits stack sep addr idx z
    rw [StartRow.pointer, idx] at run
    have next : i.val + 1 = 128-n := by simp only [i]; omega
    rw [NextRow.exitPC, next] at ip
    rw [next] at ix
    rw [events]
    by_cases last : n = 0
    · subst n
      rw [ite_eq_left rfl] at ip
      rw [events, List.append_nil]
      exact ⟨v, run, ip, kept⟩
    · rw [ite_eq_right (by omega)] at ip
      obtain ⟨t, rest, exit, k⟩ := ih v (fun j => u (j+2440)) (by rw [kept.mem]; exact hm) ip
        (by rw [kept.sp]; exact stack) (by rw [kept.sp]; exact sep)
        (by rw [kept.slices]; exact aligned) (by rw [kept.slices]; exact slices)
        (by omega) ix (by rw [kept.mem,kept.sp]; exact z)
      rw [kept.sp, kept.slices] at rest
      rw [show 2440*(n+1) = 2440+2440*n by omega]
      exact ⟨t, Link.runM_append run rest, exit, k.mem.trans kept.mem, k.slices.trans kept.slices,
        k.sp.trans kept.sp, k.bp.trans kept.bp, k.mx.trans kept.mx⟩

end Hinoki.ZeroSlices
