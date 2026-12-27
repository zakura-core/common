import Hinoki.Pcl.Prologue
import Machine.Scan

/-! The four instructions in trace_packing::reduce which prepare the
arguments and call accumulate_shifted. Addresses use the kernel entry as
their origin so the relative call can be checked at any load address. -/
namespace Hinoki.Pcl.Caller
open Isa Isa.Core Machine

def code : List Byte := [
  0x48, 0x8d, 0xbc, 0x24, 0x10, 0x01, 0x00, 0x00, -- lea rdi,[rsp+0x110]
  0x48, 0x8b, 0x74, 0x24, 0x50,                   -- mov rsi,[rsp+0x50]
  0x4c, 0x89, 0xf2,                               -- mov rdx,r14
  0xe8, 0x86, 0xfc, 0xff, 0xff]                   -- call accumulate_shifted

def image : Image := ⟨false, code, [0, 8, 13, 16, 21], []⟩

def site (base : W) := base + 0x365
def values (s : State) := s.reg 4 + 0x110
def weights (s : State) := s.mem.word (s.reg 4 + 0x50) 8 0

private def load : Micro :=
  { acc := some { addr := .add (.reg 4) (.c 0x50), size := 8, load := true },
    sets := [(6, .m 0)], leaks := [.m 0] }

def inputSlices (s : State) := s.reg 14

private theorem lea : decode image 0 =
    some (regs [(7, .add (.reg 4) (.c 0x110))], 8) := by decide +kernel
private theorem mov : decode image 8 = some (load, 5) := by decide +kernel
private theorem slices : decode image 13 = some (regs [(2, .reg 14)], 3) := by decide +kernel
private theorem call : decode image 16 =
    some (X86.pushWord .next (.jump (.add .next (.c 0xfffffffffffffc86))), 5) := by decide +kernel

def events (base : W) (s : State) : List Event := [
  quiet (site base), ⟨site base + 8, s.reg 4 + 0x50, 8, false, [weights s]⟩,
  quiet (site base + 13), Prologue.store (site base + 16) (s.reg 4 - 8)]

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base
  sp : t.reg 4 = s.reg 4 - 8
  out : t.reg 7 = values s
  src : t.reg 6 = weights s
  slices : t.reg 2 = inputSlices s
  saved : ∀ l, l ∈ calleeSaved → t.reg l = s.reg l
  ret : t.mem.word (s.reg 4 - 8) 8 0 = base + 0x37a
  frame : ∀ a, ¬ Within a (s.reg 4 - 8) 8 → t.mem a = s.mem a

private theorem one (bmi1 : Bool) {a n : Nat} {s t : State} {e : Event} {u : Loc → W}
    {μ : Micro} {base : W}
    (d : decode image a = some (μ,n)) (notScan : code[a]?.any (· != 0xf3))
    (hm : image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (h : μ.step (fun _ => 0) (base + BitVec.ofNat 64 (a+n)) u s = some (t,e)) :
    Scan.step bmi1 u s = some (t,[e]) := by
  obtain ⟨b, hb, ne⟩ := (Option.any_eq_true _ _).mp notScan
  have first : s.mem s.rip ≠ 0xf3 := by
    rw [pc, hm a b hb]
    exact bne_iff_ne.mp ne
  rw [Scan.step, ite_eq_right (fun bad => first bad.2)]
  exact Indirect.ordinary ((stepAt rfl d hm pc u).trans h)

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : image.In (site base) s.mem) (pc : s.rip = site base) (room : 8 ≤ (s.reg 4).toNat) :
    ∃ t, Scan.run bmi1 4 u s = some (t, events base s) ∧ Post base s t := by
  let a : State := ⟨fun r => if r = 7 then values s else s.reg r, s.mem, site base + 8⟩
  let b : State := ⟨fun r => if r = 6 then weights s else a.reg r, s.mem, site base + 13⟩
  let c : State := ⟨fun r => if r = 2 then inputSlices s else b.reg r, s.mem, site base + 16⟩
  let t : State := ⟨fun r => if r = 4 then s.reg 4 - 8 else c.reg r,
    s.mem.write (s.reg 4 - 8) 8 [base + 0x37a], base⟩
  have first : Scan.step bmi1 (u 0) s = some (a, [quiet (site base)]) := by
    refine one bmi1 lea (by decide) hm (by rw [pc]; exact (BitVec.add_zero _).symm) ?_
    change some (a, quiet s.rip) = _
    rw [pc]
  have second : Scan.step bmi1 (u 1) a = some (b,
      [⟨site base + 8, s.reg 4 + 0x50, 8, false, [weights s]⟩]) := by
    refine one bmi1 mov (by decide) (base := site base) hm rfl ?_
    simp only [load, Micro.step, Nat.mod_one]
    rfl
  have third : Scan.step bmi1 (u 2) b = some (c,[quiet (site base + 13)]) :=
    one bmi1 slices (by decide) (base := site base) hm rfl rfl
  have fourth : Scan.step bmi1 (u 3) c = some (t,[Prologue.store (site base + 16) (s.reg 4 - 8)]) := by
    refine one bmi1 call (by decide) (base := site base) hm rfl ?_
    simp only [X86.pushWord, Micro.step, Nat.mod_one]
    change some ((⟨fun r => if r = 4 then c.reg 4 - 8 else c.reg r,
      s.mem.write (c.reg 4 - 8) 8 [site base + 21], site base + 21 + 0xfffffffffffffc86⟩ : State),
      Prologue.store (site base + 16) (c.reg 4 - 8)) = _
    rw [show c.reg 4 = s.reg 4 by rfl, show site base + 21 = base + 0x37a by rw [site, BitVec.add_assoc]; rfl,
        BitVec.add_assoc, show (0x37a : W) + 0xfffffffffffffc86 = 0#64 by decide, BitVec.add_zero]
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, ?_, Prologue.read_same _ _ _, ?_⟩
  · rw [Scan.run, first]
    simp only [bind, Option.bind, Scan.run, second, third, fourth, pure]
    rfl
  · intro r hr
    have ok : r ≠ 4 ∧ r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false, Loc.mxcsr] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [t, c, b, a, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, ite_false]
  · intro x h
    exact Prologue.write_out _ _ _ _ (by
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega) h

end Hinoki.Pcl.Caller
