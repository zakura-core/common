import Hinoki.Ordinary
import Hinoki.Iteration

/-! The indexed loads, zero test and zero-weight path execute identically
in both CPU modes. The weight stores must preserve the kernel image. -/
namespace Hinoki.InspectScan
open Isa Isa.Core Machine

theorem plain (base p : W) :
    ∀ e ∈ Iteration.events base p, Scan.Plain Kernel.image base e := by
  simp only [Iteration.events, Load.events, Branch.events, List.forall_mem_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Ordinary.silent (by decide +kernel)
  · exact Ordinary.silent (by decide +kernel)
  · exact ⟨⟨0xa5, 0x4a, rfl, rfl, by decide⟩, nofun⟩
  · exact ⟨⟨0xa9, 0x4a, rfl, rfl, by decide⟩, nofun⟩
  all_goals exact Ordinary.silent (by decide +kernel)

theorem inspect (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x9e)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val) :
    ∃ t, Scan.run bmi1 7 u s = some (t, Iteration.events base (address (s.reg 4) i)) ∧
      Iteration.Inspected s t base i := by
  obtain ⟨t, run, post⟩ := Iteration.inspect s u base i hm pc idx
  exact ⟨t, Scan.lift bmi1 hm run (plain base _), post⟩

theorem zero (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x9e)
    (fits : base.toNat + 372 ≤ 2^64)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (sep : Apart base 372 (s.reg 4) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (z : weight s.mem (s.reg 4) i = 0) :
    ∃ t, Scan.run bmi1 19 u s = some (t, Iteration.zeroEvents base (address (s.reg 4) i)) ∧
      Advance.Post s t base i := by
  obtain ⟨t, run, post⟩ := Iteration.zero s u base i hm pc fits stack sep idx z
  refine ⟨t, Scan.lift bmi1 hm run ?_, post⟩
  rw [Iteration.zeroEvents, List.forall_mem_append]
  have slot := address_nat stack i
  exact ⟨plain base _, Ordinary.advance base _ fits (by omega) (by unfold Apart at *; omega)⟩

end Hinoki.InspectScan
