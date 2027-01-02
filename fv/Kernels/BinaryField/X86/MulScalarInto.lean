import Machine.X86.SliceGuard
import Machine.X86.Threshold

/-! Length check at a System V mul_scalar_into entry. The caller passes
two equally sized slices, plus the scalar in R9:R8. -/
namespace Kernels.BinaryField.X86.MulScalarInto
open Isa Isa.Core Machine Machine.SliceGuard

structure Layout (I : Image) (disp : W) extends SliceGuard.Layout I 4 disp where
  sub : Scan.Decodes I 0 4 (regs (reserve 24))

structure Valid (I : Image) (b : W) (s : State) : Prop where
  image : I.In b s.mem
  pc : s.rip = b
  room : Room I b (s.reg 4 - 24)
  equal : s.reg 1 = s.reg 6

def trace (b sp : W) := quiet b :: SliceGuard.events b (sp-24) 4

structure Post (I : Image) (b : W) (s t : State) : Prop where
  pc : t.rip = b + 23
  stack : t.reg 4 = s.reg 4 - 24
  memory : t.mem = saved s.mem (s.reg 4 - 24) (s.reg 6)
  image : I.In b t.mem
  kept : ∀ r : Loc, r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

theorem enter {I : Image} {disp b : W} {s : State} (layout : Layout I disp)
    (h : Valid I b s) (bmi1 : Bool) (u : Choices) :
    ∃ t, Scan.run bmi1 5 u s = some (t, trace b (s.reg 4)) ∧ Post I b s t := by
  let v := update s (b+4) (u 0) (reserve 24) []
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet b]) := by
    refine Scan.atOffset bmi1 layout.x layout.sub h.image
      (by rw [h.pc]; exact (BitVec.add_zero _).symm) ?_
    change some (v, quiet s.rip) = _
    rw [h.pc]
  have last := guard bmi1 layout.toLayout v (fun j => u (j+1))
    (base := b) h.image rfl h.room h.equal
  refine ⟨_, Scan.cons one last, rfl, rfl, rfl, ?_, ?_⟩
  · exact mapped (mapped h.image h.room (s.reg 6) (d := 8) (by decide))
      h.room (s.reg 6) (d := 16) (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h4,cf,ofl,zf,sf⟩ := hr
    simp only [checked, v, update, reserve, compareLengths, X86.subFlags, X86.zs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, setAll,
      h4, cf, ofl, zf, sf, ite_false]

def test := X86.logicFlags 64 (.and (.reg 6) (.reg 6))

def jz (d : W) : Micro := { next := .branch (.reg .zf) (.add .next (.c d)) }

theorem zeroCheck {I : Image} {b d : W} {a n : Nat} {s : State}
    (x : I.a64 = false) (h : Scan.Decodes I a 3 (regs test))
    (br : Scan.Decodes I (a+3) n (jz d))
    (mem : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (bmi1 : Bool) (u : Choices) :
    ∃ t, Scan.run bmi1 2 u s = some (t,[quiet s.rip,quiet (b + BitVec.ofNat 64 (a+3))]) ∧
      t.rip = b + BitVec.ofNat 64 (a+3+n) + (if s.reg 6 = 0 then d else 0) ∧
      t.mem = s.mem ∧ ∀ r : Loc, r ∉ [Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r := by
  let v := update s (b+BitVec.ofNat 64 (a+3)) (u 0) test []
  let p := b + BitVec.ofNat 64 (a+3+n)
  let t := {v with rip := p + if s.reg 6 = 0 then d else 0}
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet s.rip]) :=
    Scan.atOffset bmi1 x h mem pc rfl
  have two : Scan.step bmi1 (u 1) v = some (t,[quiet (b + BitVec.ofNat 64 (a+3))]) := by
    refine Scan.atOffset bmi1 x br mem rfl ?_
    change some ((⟨v.reg, v.mem, if W.ofBool (decide (s.reg 6 &&& s.reg 6 = 0)) = 0
      then p else p + d⟩ : State), quiet v.rip) = _
    rw [BitVec.and_self]
    by_cases q : s.reg 6 = 0 <;> simp only [q, t, ite_true, ite_false,
      decide_true, decide_false, show p + (0 : W) = p by exact BitVec.add_zero p] <;> rfl
  refine ⟨t,?_,rfl,rfl,?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, pure]
    rfl
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    obtain ⟨cf,ofl,zf,sf⟩ := hl
    simp only [t,v,update,test,X86.logicFlags,X86.zs,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,setAll,cf,ofl,zf,sf,ite_false]

end Kernels.BinaryField.X86.MulScalarInto
