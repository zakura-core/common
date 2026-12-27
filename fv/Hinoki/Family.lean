import Hinoki.BuildRow
import Hinoki.Pcl.BuildRow
import Hinoki.RowExample
import Hinoki.Pcl.RowExample

/-! The two x86-64 experimental-field executables select the implementation
at compile time. There is no runtime CPUID branch in this row. The launcher
must choose a compatible executable. BMI1 only affects the scan semantics. -/
namespace Hinoki.Family
open Isa Isa.Core Machine Spec.TracePacking

inductive Build where
  | avx2
  | pclmul

structure Host where
  pclmulqdq : Bool
  avx2 : Bool
  vpclmulqdq : Bool
  ymmEnabled : Bool
  bmi1 : Bool

def Compatible (b : Build) (cpu : Host) : Prop :=
  cpu.pclmulqdq = true ∧
    (b = .avx2 → cpu.avx2 = true ∧ cpu.vpclmulqdq = true ∧ cpu.ymmEnabled = true)

structure Valid (b : Build) (cpu : Host) (base target : W) (scratch : Nat) (s : State) : Prop where
  host : Compatible b cpu
  layout : match b with
    | .avx2 => BuildRow.Valid base target scratch s
    | .pclmul => Pcl.BuildRow.Valid base target scratch s

/-- Both binaries read exactly the same fields at the row boundary. -/
def inputs (s : State) : Inputs := BuildRow.inputs s

def values (b : Build) (s : State) := match b with
  | .avx2 => Caller.values s
  | .pclmul => Pcl.Caller.values s

def continuation (b : Build) (base : W) := match b with
  | .avx2 => BuildRow.continuation base
  | .pclmul => Pcl.BuildRow.continuation base

def steps (b : Build) := match b with
  | .avx2 => BuildRow.steps
  | .pclmul => Pcl.BuildRow.steps

def before (b : Build) (base target : W) (s t a : State) := match b with
  | .avx2 => BuildRow.before base target s t a
  | .pclmul => Pcl.BuildRow.before base target s t a

def after (b : Build) (base : W) (a w : State) := match b with
  | .avx2 => AccumulateShifted.afterEvents base a w
  | .pclmul => Pcl.AccumulateShifted.afterEvents base a w

structure Result (b : Build) (base : W) (scratch : Nat) (s z : State) : Prop where
  pc : z.rip = continuation b base
  sp : z.reg 4 = s.reg 4
  claim : z.reg 5 = s.reg 5
  slices : z.reg 14 = s.reg 14
  seeds : z.reg 15 = s.reg 15
  output : view z.mem (values b s) = proverRow (inputs s)
  frame : ∀ x, ¬ Within x (ReduceCall.bottom s scratch) (scratch+2096) →
    ¬ Within x (values b s) 2048 → z.mem x = s.mem x

/-- Execute to the external copy, then resume from any permitted return.
The per-build theorems additionally expose the loop invariant, the kernel
entry contract, and the exact number of instructions after the copy. -/
theorem correct (b : Build) (cpu : Host) {base target : W} {scratch : Nat} {s : State}
    (h : Valid b cpu base target scratch s) (u : Choices) :
    ∃ t a c, Scan.run cpu.bmi1 (steps b + 15) u s = some (c, before b base target s t a) ∧
      Libc.Args target scratch c ∧ (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ n z, Scan.run cpu.bmi1 n u' w = some (z, after b base a w) ∧
          Result b base scratch s z := by
  cases b
  · obtain ⟨t,a,c,run,_,_,_,args,possible,tail⟩ := BuildRow.correct cpu.bmi1
      (base := base) (target := target) (scratch := scratch) (s := s) h.layout u
    refine ⟨t,a,c,run,args,possible,?_⟩
    intro w ret u'
    obtain ⟨z,finish,r⟩ := tail w ret u'
    exact ⟨_,z,finish,r.pc,r.sp,r.claim,r.slices,r.seeds,r.output,r.frame⟩
  · obtain ⟨t,a,c,run,_,_,_,args,possible,tail⟩ := Pcl.BuildRow.correct cpu.bmi1
      (base := base) (target := target) (scratch := scratch) (s := s) h.layout u
    refine ⟨t,a,c,run,args,possible,?_⟩
    intro w ret u'
    obtain ⟨z,finish,r⟩ := tail w ret u'
    exact ⟨_,z,finish,r.pc,r.sp,r.claim,r.slices,r.seeds,r.output,r.frame⟩

theorem agree {b d : Build} {base base' : W} {n n' : Nat} {s s' z z' : State}
    (r : Result b base n s z) (r' : Result d base' n' s' z')
    (same : inputs s = inputs s') : view z.mem (values b s) = view z'.mem (values d s') := by
  rw [r.output, r'.output, same]

/-- A single nonzero logical input has valid concrete layouts in both images,
including on a host without AVX for the PCLMUL-only executable. -/
theorem possible (b : Build) (cpu : Host) (host : Compatible b cpu) :
    ∃ s, Valid b cpu 0x400000 0x50000 4096 s ∧
      inputs s = ⟨fun _ => 1, 1, 1, fun _ => 1, fun _ => 1⟩ := by
  cases b
  · obtain ⟨s,h,m,t,x,y,z⟩ := BuildRow.possible
    refine ⟨s,⟨host,h⟩,?_⟩
    unfold inputs BuildRow.inputs view
    rw [m,t,funext x,funext y,funext z]
  · obtain ⟨s,h,m,t,x,y,z⟩ := Pcl.BuildRow.possible
    refine ⟨s,⟨host,h⟩,?_⟩
    change Pcl.BuildRow.inputs s = _
    unfold Pcl.BuildRow.inputs view
    rw [m,t,funext x,funext y,funext z]

end Hinoki.Family
