import Hinoki.Lane

/-! Visit the 128 weights for one slice. Each lane's mask determines how
many instructions execute, so the next lane draws its choices after the
actual event count. The dual basis and slice stay fixed throughout. -/
namespace Hinoki.Visit
open Isa Isa.Core Machine Spec.TracePacking

def events (base sp out dual : W) (basis : Row) (slice : Spec.F128.Element) :
    Nat → Rows → List Event
  | 0, _ => []
  | n+1, r =>
    Lane.events base sp out dual (lane n) (r.weights (lane n)) ++
      events base sp out dual basis slice n (Spec.TracePacking.update basis slice (lane n) r)

structure Post (base : W) (s t : State) : Prop where
  stable : Stable base s t
  pc : t.rip = base + 0x40
  outer : t.reg 0 = s.reg 0
  result : buffers t = visit (view s.mem (s.reg 1)) (Product.slice s) 128 (buffers s)

/-- With no lanes left the row test has already transferred control to
the outer counter. Otherwise RDX indexes the first of the remaining lanes. -/
private theorem suffix (bmi1 : Bool) (n : Nat) (s : State) (u : Choices) (base : W)
    (l : Layout base s) (bound : n ≤ 128)
    (pc : s.rip = if n = 0 then base+0x40 else base+0x9e)
    (idx : s.reg 2 = BitVec.ofNat 64 (128-n))
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    Scan.Runs bmi1 s u (events base (s.reg 4) (s.reg 14) (s.reg 1)
      (view s.mem (s.reg 1)) (Product.slice s) n (buffers s)) fun t =>
        Stable base s t ∧ t.rip = base+0x40 ∧ t.reg 0 = s.reg 0 ∧
        buffers t = visit (view s.mem (s.reg 1)) (Product.slice s) n (buffers s) := by
  induction n generalizing s u with
  | zero =>
    have same : Stable base s s :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, l.safe.code, fun _ _ _ => rfl⟩
    exact ⟨s, rfl, same, by simpa using pc, rfl, rfl⟩
  | succ n ih =>
    let es := Lane.events base (s.reg 4) (s.reg 14) (s.reg 1) (lane n) ((buffers s).weights (lane n))
    obtain ⟨v, first, p⟩ := Lane.correct bmi1 s u base (lane n) l (by simpa using pc) idx cross
    have next : (lane n).val + 1 = 128-n := by simp only [lane]; omega
    have ip : v.rip = if n = 0 then base+0x40 else base+0x9e := by
      rw [p.pc, Advance.exitPC, next]
      simp only [show 128-n = 128 ↔ n = 0 by omega]
    obtain ⟨t, last, stable, exit, outer, result⟩ :=
      ih v (fun j => u (j+es.length)) (p.stable.layout l) (by omega) ip
        (by rw [p.index, next]) p.cross
    have basis : view v.mem (v.reg 1) = view s.mem (s.reg 1) := by
      rw [p.stable.basis, p.stable.read l.basis]
    rw [basis, p.slice, p.result] at last result
    rw [p.stable.sp, p.stable.values, p.stable.basis] at last
    refine ⟨t, ?_, p.stable.trans stable, exit, outer.trans p.outer, ?_⟩
    · rw [events, List.length_append]
      exact Scan.append first last
    · rw [visit]; exact result

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (l : Layout base s) (pc : s.rip = base+0x9e) (idx : s.reg 2 = 0)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    Scan.Runs bmi1 s u (events base (s.reg 4) (s.reg 14) (s.reg 1)
      (view s.mem (s.reg 1)) (Product.slice s) 128 (buffers s)) (Post base s) := by
  obtain ⟨t, run, stable, exit, outer, result⟩ :=
    suffix bmi1 128 s u base l (by decide) pc idx cross
  exact ⟨t, run, stable, exit, outer, result⟩

end Hinoki.Visit
