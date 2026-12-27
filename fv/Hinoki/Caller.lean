import Hinoki.Prologue
import Machine.Scan

/-! The four instructions in trace_packing::reduce which prepare the
arguments and call accumulate_shifted. Addresses use the kernel entry as
their origin so the relative call can be checked at any load address. -/
namespace Hinoki.Caller
open Isa Isa.Core Machine

def code : List Byte := [
  0x48, 0x8d, 0xbc, 0x24, 0x30, 0x02, 0x00, 0x00, -- lea rdi,[rsp+0x230]
  0x48, 0x8b, 0x74, 0x24, 0x38,                   -- mov rsi,[rsp+0x38]
  0xc5, 0xf8, 0x77,                               -- vzeroupper
  0xe8, 0x78, 0xfa, 0xff, 0xff]                   -- call accumulate_shifted

def image : Image := ⟨false, code, [0, 8, 13, 16, 21], []⟩

def site (base : W) := base + 0x573
def values (s : State) := s.reg 4 + 0x230
def weights (s : State) := s.mem.word (s.reg 4 + 0x38) 8 0

private def load : Micro :=
  { acc := some { addr := .add (.reg 4) (.c 0x38), size := 8, load := true },
    sets := [(6, .m 0)], leaks := [.m 0] }

private def upper : List (Loc × E) :=
  (List.range 16).flatMap fun r => (List.range 6).map fun l => (Loc.v r (l+2), E.c 0)

private theorem lea : decode image 0 =
    some (regs [(7, .add (.reg 4) (.c 0x230))], 8) := by decide +kernel
private theorem mov : decode image 8 = some (load, 5) := by decide +kernel
private theorem zero : decode image 13 = some (regs upper, 3) := by decide +kernel
private theorem call : decode image 16 =
    some (X86.pushWord .next (.jump (.add .next (.c 0xfffffffffffffa78))), 5) := by decide +kernel

def events (base : W) (s : State) : List Event := [
  quiet (site base), ⟨site base + 8, s.reg 4 + 0x38, 8, false, [weights s]⟩,
  quiet (site base + 13), Prologue.store (site base + 16) (s.reg 4 - 8)]

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base
  sp : t.reg 4 = s.reg 4 - 8
  out : t.reg 7 = values s
  src : t.reg 6 = weights s
  slices : t.reg 2 = s.reg 2
  saved : ∀ l, l ∈ calleeSaved → t.reg l = s.reg l
  ret : t.mem.word (s.reg 4 - 8) 8 0 = base + 0x588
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

private theorem untouched (r : Loc) (hr : r < 32) (reg : Loc → W) (writes : List (Loc × W))
    (hi : ∀ p ∈ writes, 32 ≤ p.1) : setAll reg writes r = reg r := by
  induction writes generalizing reg with
  | nil => rfl
  | cons a rest ih =>
    have ha := hi a (by simp)
    rw [setAll, ih _ (fun p h => hi p (by simp [h]))]
    exact ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr ha))

private theorem keep (s : State) (nx : W) (u : Loc → W) (r : Loc) (hr : r < 32) :
    (update s nx u upper []).reg r = s.reg r := by
  apply untouched r hr
  simp only [List.map_nil, List.append_nil, List.mem_map, upper, List.mem_flatMap]
  rintro _ ⟨_, ⟨k, _, l, _, rfl⟩, rfl⟩
  change 32 ≤ 32 + 8*k + (l+2)
  omega

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : image.In (site base) s.mem) (pc : s.rip = site base) (room : 8 ≤ (s.reg 4).toNat) :
    ∃ t, Scan.run bmi1 4 u s = some (t, events base s) ∧ Post base s t := by
  let a : State := ⟨fun r => if r = 7 then values s else s.reg r, s.mem, site base + 8⟩
  let b : State := ⟨fun r => if r = 6 then weights s else a.reg r, s.mem, site base + 13⟩
  let c := update b (site base + 16) (u 2) upper []
  let t : State := ⟨fun r => if r = 4 then s.reg 4 - 8 else c.reg r,
    s.mem.write (s.reg 4 - 8) 8 [base + 0x588], base⟩
  have sp : c.reg 4 = s.reg 4 := keep b _ _ _ (by decide)
  have preserve (r : Loc) (low : r < 32) (ne : r ≠ 4) : t.reg r = b.reg r := by
    change (if r = 4 then s.reg 4 - 8 else c.reg r) = _
    rw [ite_eq_right ne]
    exact keep b (site base + 16) (u 2) r low
  have first : Scan.step bmi1 (u 0) s = some (a, [quiet (site base)]) := by
    refine one bmi1 lea (by decide) hm (by rw [pc]; exact (BitVec.add_zero _).symm) ?_
    change some (a, quiet s.rip) = _
    rw [pc]
  have second : Scan.step bmi1 (u 1) a = some (b,
      [⟨site base + 8, s.reg 4 + 0x38, 8, false, [weights s]⟩]) := by
    refine one bmi1 mov (by decide) (base := site base) hm rfl ?_
    simp only [load, Micro.step, Nat.mod_one]
    rfl
  have third : Scan.step bmi1 (u 2) b = some (c,[quiet (site base + 13)]) :=
    one bmi1 zero (by decide) (base := site base) hm rfl rfl
  have fourth : Scan.step bmi1 (u 3) c = some (t,[Prologue.store (site base + 16) (s.reg 4 - 8)]) := by
    refine one bmi1 call (by decide) (base := site base) hm rfl ?_
    simp only [X86.pushWord, Micro.step, Nat.mod_one]
    change some ((⟨fun r => if r = 4 then c.reg 4 - 8 else c.reg r,
      s.mem.write (c.reg 4 - 8) 8 [site base + 21], site base + 21 + 0xfffffffffffffa78⟩ : State),
      Prologue.store (site base + 16) (c.reg 4 - 8)) = _
    rw [sp, show site base + 21 = base + 0x588 by rw [site, BitVec.add_assoc]; rfl,
        BitVec.add_assoc, show (0x588 : W) + 0xfffffffffffffa78 = 0#64 by decide, BitVec.add_zero]
  refine ⟨t, ?_, rfl, rfl, ?_, ?_, ?_, ?_, Prologue.read_same _ _ _, ?_⟩
  · rw [Scan.run, first]
    simp only [bind, Option.bind, Scan.run, second, third, fourth, pure]
    rfl
  · rw [preserve 7 (by decide) (by decide)]; rfl
  · rw [preserve 6 (by decide) (by decide)]; rfl
  · rw [preserve 2 (by decide) (by decide)]; rfl
  · intro r hr
    have ok : r < 32 ∧ r ≠ 4 ∧ r ≠ 6 ∧ r ≠ 7 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false, Loc.mxcsr] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [preserve r ok.1 ok.2.1]
    simp only [b, a, ok.2.2.1, ok.2.2.2, ite_false]
  · intro x h
    exact Prologue.write_out _ _ _ _ (by
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega) h

end Hinoki.Caller
