import Hinoki.Pcl.Ordinary
import Hinoki.Pcl.Setup
import Hinoki.Pcl.StartRow
import Hinoki.Pcl.NextRow
import Hinoki.Pcl.Epilogue

/-! The setup, outer-loop control and return use the ordinary semantics
in both scan modes. Retain every event, including the POP reload values. -/
namespace Hinoki.Pcl.OuterScan
open Isa Isa.Core Machine

private theorem read {base k p : W} {size : Nat} {leaks : List W} (ok : Ordinary.ordinary k) :
    Scan.Plain Kernel.image base ⟨base+k, p, size, false, leaks⟩ :=
  ⟨(Ordinary.silent (base := base) ok).1, nofun⟩

theorem setup (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x24) :
    ∃ t, Scan.run bmi1 5 u s = some (t, Setup.events base) ∧ Setup.Post base s t := by
  obtain ⟨t, run, post⟩ := Setup.correct s u base hm pc
  refine ⟨t, Scan.lift bmi1 hm run ?_, post⟩
  simp only [Setup.events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨Ordinary.silent ?_, Ordinary.silent ?_, Ordinary.silent ?_,
    Ordinary.silent ?_, Ordinary.silent ?_⟩
  all_goals decide +kernel

theorem start (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x50)
    (aligned : (StartRow.pointer s).toNat % 16 = 0) :
    ∃ t, Scan.run bmi1 5 u s = some (t, StartRow.events base (StartRow.pointer s)) ∧
      StartRow.Post base s t := by
  obtain ⟨t, run, post⟩ := StartRow.correct s u base hm pc aligned
  refine ⟨t, Scan.lift bmi1 hm run ?_, post⟩
  simp only [StartRow.events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨read ?_, Ordinary.silent ?_, Ordinary.silent ?_, Ordinary.silent ?_, Ordinary.silent ?_⟩
  all_goals decide +kernel

theorem next (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x40)
    (idx : s.reg 0 = BitVec.ofNat 64 (16*i.val)) :
    ∃ t, Scan.run bmi1 3 u s = some (t, NextRow.events base) ∧
      t.rip = NextRow.exitPC base i ∧ t.mem = s.mem ∧
      t.reg 0 = BitVec.ofNat 64 (16*(i.val+1)) ∧
      ∀ r : Loc, r ∉ [0, Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r := by
  obtain ⟨t, run, post⟩ := NextRow.correct s u base i hm pc idx
  refine ⟨t, Scan.lift bmi1 hm run ?_, post⟩
  simp only [NextRow.events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨Ordinary.silent ?_, Ordinary.silent ?_, Ordinary.silent ?_⟩
  all_goals decide +kernel

theorem exit (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x173) :
    ∃ t, Scan.run bmi1 7 u s = some (t, Epilogue.events base (s.reg 4) s.mem) ∧
      Epilogue.Post s t := by
  obtain ⟨t, run, post⟩ := Epilogue.correct s u base hm pc
  refine ⟨t, Scan.lift bmi1 hm run ?_, post⟩
  simp only [Epilogue.events, Epilogue.reload, Epilogue.retEvent, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨Ordinary.silent ?_, read ?_, read ?_, read ?_, read ?_, read ?_, read ?_⟩
  all_goals decide +kernel

end Hinoki.Pcl.OuterScan
