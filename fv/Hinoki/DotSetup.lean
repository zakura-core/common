import Hinoki.DotHelperCall

/-! Initialize the 48-byte ProductSum and pass both slice descriptors
to the length-selected helper. The two 32-byte stores overlap by 16. -/
namespace Hinoki.DotSetup
open Isa Isa.Core Machine

def zeros (m : Mem) (p : W) := m.write p 32 [0,0,0,0]
def init (m : Mem) (sp : W) := zeros (zeros m (sp+32)) (sp+16)

private theorem zeros_eq (m : Mem) (p a : W) (bound : p.toNat + 32 ≤ 2^64) :
    zeros m p a = if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 32 then 0 else m a := by
  have zero (j : Nat) (hj : j < 32) : byteOf [0,0,0,0] j = 0 := by
    have all : ∀ i : Fin 32, byteOf [0,0,0,0] i.val = 0 := by decide +kernel
    exact all ⟨j,hj⟩
  unfold zeros Mem.write
  split
  · rename_i h
    rw [zero _ h, ite_eq_left]
    rw [BitVec.toNat_sub] at h; omega
  · rename_i h
    rw [ite_eq_right]
    rw [BitVec.toNat_sub] at h; omega

theorem init_eq (m : Mem) (sp a : W) (bound : sp.toNat + 64 ≤ 2^64) :
    init m sp a = if sp.toNat+16 ≤ a.toNat ∧ a.toNat < sp.toNat+64 then 0 else m a := by
  have p : (sp+16).toNat = sp.toNat+16 := by
    rw [BitVec.toNat_add, show (16 : W).toNat = 16 by rfl]; omega
  have q : (sp+32).toNat = sp.toNat+32 := by
    rw [BitVec.toNat_add, show (32 : W).toNat = 32 by rfl]; omega
  unfold init
  rw [zeros_eq _ _ _ (by omega), zeros_eq _ _ _ (by omega)]
  grind

structure Safe (base sp : W) : Prop where
  fits : base.toNat + Dot.image.bytes.length ≤ 2^64
  stack : sp.toNat + 64 ≤ 2^64
  apart : Apart base Dot.image.bytes.length sp 64

private theorem mapped {base sp : W} {m : Mem}
    (hm : Dot.image.In base m) (safe : Safe base sp)
    {d : W} (small : d.toNat ≤ 32) : Dot.image.In base (zeros m (sp+d)) := by
  intro k b h
  have hk := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨fit, stack, sep⟩ := safe
  rw [zeros_eq, ite_eq_right]
  · exact hm k b h
  · unfold Apart at sep
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_add]; omega

private def clear := regs (X86.Vec.setLanes 0 2 fun _ => .c 0)
private def store (d : W) : Micro :=
  { acc := some { addr := .add (.reg 4) (.c d), size := 32,
                   store := [.reg (.v 0 0), .reg (.v 0 1), .reg (.v 0 2), .reg (.v 0 3)] } }

private theorem left : Scan.Decodes Dot.image 0x1d 3 (regs [(6,.reg 7)]) := by decide +kernel
private theorem vxor : Scan.Decodes Dot.image 0x20 4 clear := by decide +kernel
private theorem high : Scan.Decodes Dot.image 0x24 6 (store 32) := by decide +kernel
private theorem low : Scan.Decodes Dot.image 0x2a 6 (store 16) := by decide +kernel
private theorem lea : Scan.Decodes Dot.image 0x30 5 (regs [(7,.add (.reg 4) (.c 16))]) := by
  decide +kernel
private theorem right : Scan.Decodes Dot.image 0x35 3 (regs [(1,.reg 0)]) := by decide +kernel
private theorem count : Scan.Decodes Dot.image 0x38 3 (regs [(8,.reg 2)]) := by decide +kernel

def write (pc p : W) : Event := ⟨pc,p,32,true,[]⟩

def events (b sp : W) :=
  [quiet (b+0x1d), quiet (b+0x20), write (b+0x24) (sp+32), write (b+0x2a) (sp+16),
   quiet (b+0x30), quiet (b+0x35), quiet (b+0x38)]

structure Post (b : W) (s t : State) : Prop where
  pc : t.rip = b+0x3b
  output : t.reg 7 = s.reg 4+16
  left : t.reg 6 = s.reg 7
  right : t.reg 1 = s.reg 0
  count : t.reg 2 = s.reg 2
  equal : t.reg 8 = t.reg 2
  sp : t.reg 4 = s.reg 4
  memory : t.mem = init s.mem (s.reg 4)
  code : Dot.image.In b t.mem
  kept : ∀ r : Loc, r ∈ calleeSaved → t.reg r = s.reg r

theorem correct (bmi1 : Bool) (b : W) (s : State) (u : Choices)
    (hm : Dot.image.In b s.mem) (pc : s.rip = b + 0x1d) (safe : Safe b (s.reg 4)) :
    ∃ t, Scan.run bmi1 7 u s = some (t, events b (s.reg 4)) ∧ Post b s t := by
  let sp := s.reg 4
  let v := update s (b+0x20) (u 0) [(6,.reg 7)] []
  let w := update v (b+0x24) (u 1) (X86.Vec.setLanes 0 2 fun _ => .c 0) []
  let x := {w with rip := b+0x2a, mem := zeros s.mem (sp+32)}
  let y := {x with rip := b+0x30, mem := init s.mem sp}
  let z := update y (b+0x35) (u 4) [(7,.add (.reg 4) (.c 16))] []
  let q := update z (b+0x38) (u 5) [(1,.reg 0)] []
  let t := update q (b+0x3b) (u 6) [(8,.reg 2)] []
  have hx : Dot.image.In b x.mem := mapped hm safe (by decide)
  have hy : Dot.image.In b y.mem := mapped hx safe (by decide)
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet (b+0x1d)]) := by
    refine Scan.atOffset bmi1 rfl left hm pc ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v = some (w,[quiet (b+0x20)]) :=
    Scan.atOffset bmi1 rfl vxor (base := b) hm rfl rfl
  have three : Scan.step bmi1 (u 2) w = some (x,[write (b+0x24) (sp+32)]) := by
    refine Scan.atOffset bmi1 rfl high (base := b) hm rfl ?_
    simp only [store, Micro.step, Nat.mod_one]
    rfl
  have four : Scan.step bmi1 (u 3) x = some (y,[write (b+0x2a) (sp+16)]) := by
    refine Scan.atOffset bmi1 rfl low hx rfl ?_
    simp only [store, Micro.step, Nat.mod_one]
    rfl
  have five : Scan.step bmi1 (u 4) y = some (z,[quiet (b+0x30)]) :=
    Scan.atOffset bmi1 rfl lea hy rfl rfl
  have six : Scan.step bmi1 (u 5) z = some (q,[quiet (b+0x35)]) :=
    Scan.atOffset bmi1 rfl right (base := b) hy rfl rfl
  have seven : Scan.step bmi1 (u 6) q = some (t,[quiet (b+0x38)]) :=
    Scan.atOffset bmi1 rfl count (base := b) hy rfl rfl
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hy, ?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, three, four, five, six, seven, pure]
    rfl
  · intro r h
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Hinoki.DotSetup
