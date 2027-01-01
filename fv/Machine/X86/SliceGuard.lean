import Machine.ScanStep
import Isa.Abi

/-! Two System V slice lengths are spilled and compared. For equal inputs
the branch to the panic path falls through. The code may appear at any
offset and the jump displacement is checked separately for each binary. -/
namespace Machine.SliceGuard
open Isa Isa.Core

def store (pc p : W) : Event := ⟨pc, p, 8, true, []⟩

theorem write_out (m : Mem) (p v a : W)
    (bound : p.toNat + 8 ≤ 2^64) (out : ¬ Within a p 8) :
    m.write p 8 [v] a = m a := by
  unfold Within at out
  exact ite_eq_right (by rw [BitVec.toNat_sub]; omega)

def spill (offset : W) (r : Loc) : Micro :=
  { acc := some { addr := .add (.reg 4) (.c offset), size := 8, store := [.reg r] } }

def compareLengths :=
  X86.subFlags 64 (.reg 6) (.reg 1) (.c 0) (.sub (.reg 6) (.reg 1))

def jne (disp : W) : Micro :=
  { next := .branch (.op1 .eqz (.reg .zf)) (.add .next (.c disp)) }

structure Layout (I : Image) (a : Nat) (disp : W) : Prop where
  x : I.a64 = false
  first : Scan.Decodes I a 5 (spill 8 6)
  second : Scan.Decodes I (a+5) 5 (spill 16 1)
  cmp : Scan.Decodes I (a+10) 3 (regs compareLengths)
  branch : Scan.Decodes I (a+13) 6 (jne disp)

def events (base sp : W) (a : Nat) :=
  let pc := fun i => base + BitVec.ofNat 64 i
  [store (pc a) (sp+8), store (pc (a+5)) (sp+16),
   quiet (pc (a+10)), quiet (pc (a+13))]

def saved (m : Mem) (sp n : W) := (m.write (sp+8) 8 [n]).write (sp+16) 8 [n]

structure Room (I : Image) (base sp : W) : Prop where
  fits : base.toNat + I.bytes.length ≤ 2^64
  stack : sp.toNat + 24 ≤ 2^64
  apart : Apart base I.bytes.length sp 24

theorem mapped {I : Image} {base sp : W} {m : Mem}
    (hm : I.In base m) (safe : Room I base sp) (v : W)
    {d : W} (small : d.toNat ≤ 16) : I.In base (m.write (sp+d) 8 [v]) := by
  intro k b h
  have hk := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨fit, stack, sep⟩ := safe
  refine (write_out _ _ _ _ ?_ ?_).trans (hm k b h)
  · rw [BitVec.toNat_add]; omega
  · unfold Apart at sep
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

def checked (s : State) (next : W) (u : Loc → W) :=
  { update s next u compareLengths [] with mem := saved s.mem (s.reg 4) (s.reg 6) }

theorem guard {I : Image} {base disp : W} {a : Nat}
    (bmi1 : Bool) (h : Layout I a disp) (s : State) (u : Choices)
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (safe : Room I base (s.reg 4)) (eq : s.reg 1 = s.reg 6) :
    Scan.run bmi1 4 u s = some (checked s (base + BitVec.ofNat 64 (a+19)) (u 2),
      events base (s.reg 4) a) := by
  let pos := fun i => base + BitVec.ofNat 64 i
  let v := {s with rip := pos (a+5), mem := s.mem.write (s.reg 4+8) 8 [s.reg 6]}
  let w := {s with rip := pos (a+10), mem := saved s.mem (s.reg 4) (s.reg 6)}
  let z := update w (pos (a+13)) (u 2) compareLengths []
  have hv : I.In base v.mem := mapped hm safe (s.reg 6) (by decide)
  have hw : I.In base w.mem := mapped hv safe (s.reg 6) (by decide)
  have one : Scan.step bmi1 (u 0) s =
      some (v, [store (pos a) (s.reg 4+8)]) := by
    refine Scan.atOffset bmi1 h.x h.first hm pc ?_
    simp only [spill, Micro.step, Nat.mod_one]
    change some (v, store s.rip (s.reg 4+8)) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v =
      some (w, [store (pos (a+5)) (s.reg 4+16)]) := by
    refine Scan.atOffset bmi1 h.x h.second hv rfl ?_
    simp only [spill, Micro.step, Nat.mod_one]
    change some ((⟨s.reg, v.mem.write (s.reg 4+16) 8 [s.reg 1], pos (a+10)⟩ : State),
      store (pos (a+5)) (s.reg 4+16)) = _
    rw [eq]; rfl
  have three : Scan.step bmi1 (u 2) w = some (z, [quiet (pos (a+10))]) :=
    Scan.atOffset bmi1 h.x h.cmp hw rfl rfl
  have four : Scan.step bmi1 (u 3) z =
      some (checked s (pos (a+19)) (u 2), [quiet (pos (a+13))]) := by
    refine Scan.atOffset bmi1 h.x h.branch (s := z) (base := base) hw rfl ?_
    change some ((⟨z.reg, z.mem, if W.ofBool (decide (W.ofBool (decide
      (s.reg 6 - s.reg 1 = 0)) = 0)) = 0 then pos (a+19) else pos (a+19) + disp⟩ : State),
      quiet (pos (a+13))) = _
    rw [eq, BitVec.sub_self]; rfl
  rw [Scan.run, one]
  simp only [bind, Option.bind, Scan.run, two, three, four, pure]
  rfl

def reserve (size : W) :=
  let x := E.sub (.reg 4) (.c size)
  (4, x) :: X86.subFlags 64 (.reg 4) (.c size) (.c 0) x

end Machine.SliceGuard
