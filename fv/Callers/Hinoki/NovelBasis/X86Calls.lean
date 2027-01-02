import Callers.Hinoki.NovelBasis.X86Refine

/-! Abstract caller for the expansion loop. Seeding memory and preparing
argument registers are caller operations. Every multiplication executes
the x86 machine model from the linked entry on the previous call's actual
output memory. Events below are the ordered kernel events only. -/
namespace Callers.Hinoki.NovelBasis.X86
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

abbrev Trace := W → W → W → Nat → List Event

def Kernel (valid : State → Prop) (cost : Nat → Nat) (trace : Trace) :=
  ∀ s, valid s → ∀ bmi u, ∃ z, Scan.run bmi (cost (s.reg 6).toNat) u s =
    some (z,trace (s.reg 4) (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧ Post s z

def events (trace : Trace) (p sp : W) : Nat → List Event
  | 0 => []
  | i+1 => events trace p sp i ++ trace sp p (Pcl.ptr p (2^i)) (2^i)

inductive Calls (valid : State → Prop) (cost : Nat → Nat) (trace : Trace)
    (b p sp : W) (m : Mem) (weight : Element) (factor : Nat → Element)
    (bmi : Bool) (u : Nat → Choices) : Nat → Mem → List Event → Prop
  | seed : Calls valid cost trace b p sp m weight factor bmi u 0
      (Single.storeElement m p weight) []
  | step {i x es z} : Calls valid cost trace b p sp m weight factor bmi u i x es →
      valid (entry b p sp (2^i) (factor i) x) →
      Scan.run bmi (cost (2^i)) (u i) (entry b p sp (2^i) (factor i) x) =
        some (z,trace sp p (Pcl.ptr p (2^i)) (2^i)) →
      Calls valid cost trace b p sp m weight factor bmi u (i+1) z.mem
        (es ++ trace sp p (Pcl.ptr p (2^i)) (2^i))

structure Result (valid : State → Prop) (cost : Nat → Nat) (trace : Trace)
    (b p sp : W) (cap : Nat) (m : Mem) (weight : Element) (factor : Nat → Element)
    (bmi : Bool) (u : Nat → Choices) (log : Nat) (out : Mem) : Prop where
  calls : Calls valid cost trace b p sp m weight factor bmi u log out (events trace p sp log)
  expansion : Expansion 0 (view p cap m) weight factor log (view p cap out)
  values : ∀ j, j < 2^log → Single.loadElement out (Pcl.ptr p j) = value weight factor log j
  frame : Frame p sp (2^log) m out

variable {valid : State → Prop} {cost : Nat → Nat} {trace : Trace}
    {b p sp : W} {cap log : Nat} {m : Mem} {factor : Nat → Element}

private theorem values {weight : Element} {out : Mem} (fits : 2^log ≤ cap)
    (e : Expansion 0 (view p cap m) weight factor log (view p cap out)) :
    ∀ j, j < 2^log → Single.loadElement out (Pcl.ptr p j) = value weight factor log j := by
  intro j hj
  have v := (Callers.Hinoki.NovelBasis.correct e).1 j hj
  rw [Nat.zero_add,view,ite_eq_left (show j < cap by omega)] at v
  exact v

/-- Each new stage sees all previous stores. The caller supplies the
normalized factors, the common allocation and the kernel's entry facts
for memories that agree outside this allocation and the stack scratch. -/
theorem correct (kernel : Kernel valid cost trace) (layout : Layout p sp cap) (fits : 2^log ≤ cap)
    (ready : ∀ i, i < log → ∀ m', Frame p sp cap m m' →
      valid (entry b p sp (2^i) (factor i) m'))
    (weight : Element) (bmi : Bool) (u : Nat → Choices) :
    ∃ out, Result valid cost trace b p sp cap m weight factor bmi u log out := by
  induction log with
  | zero =>
    obtain ⟨eq,frame⟩ := seed layout (show 0 < cap by omega) m weight
    have e : Expansion 0 (view p cap m) weight factor 0
        (view p cap (Single.storeElement m p weight)) := by rw [eq]; exact .seed
    exact ⟨_,.seed,e,values fits e,frame⟩
  | succ i ih =>
    have pos : 0 < (2:Nat)^i := Nat.pow_pos (by decide)
    have sum : 2^(i+1) = 2^i + (2:Nat)^i := by rw [Nat.pow_succ,Nat.mul_two]
    have fit : 2^i + 2^i ≤ cap := sum ▸ fits
    obtain ⟨x,prev⟩ := ih (by omega) (fun j hj => ready j (by omega))
    have validEntry := ready i (Nat.lt_succ_self i) x (prev.frame.weaken (by omega))
    obtain ⟨z,run,post⟩ := kernel _ validEntry bmi (u i)
    have len : (BitVec.ofNat 64 (2^i)).toNat = 2^i :=
      Nat.mod_eq_of_lt (layout.split pos fit).lt
    change Scan.run bmi (cost (BitVec.ofNat 64 (2^i)).toNat) (u i)
      (entry b p sp (2^i) (factor i) x) =
      some (z,trace sp p (Pcl.ptr p (2^i)) (BitVec.ofNat 64 (2^i)).toNat) at run
    rw [len] at run
    obtain ⟨contract,frame⟩ := refineCall layout pos fit post
    have e : Expansion 0 (view p cap m) weight factor (i+1) (view p cap z.mem) :=
      .step prev.expansion (by rw [Nat.zero_add]; exact contract)
    refine ⟨z.mem,.step prev.calls validEntry run,e,values fits e,?_⟩
    rw [sum]
    exact (prev.frame.weaken (by omega)).trans frame

end Callers.Hinoki.NovelBasis.X86
