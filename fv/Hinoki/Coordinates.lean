import Hinoki.SelectBit
import Hinoki.ClearBit
import Hinoki.Row

/-! The set-bit loop in accumulate_shifted. R14 points at 128 output
elements, R15:R11 is the remaining mask, and R9:R10 is the contribution.
The loop works for any contribution, independently of how it was computed. -/
namespace Hinoki.Coordinates
open Isa Isa.Core Machine
open ClearBit (coordinate clear)

def contribution (s : State) := s.reg 9 ++ s.reg 10

def events (base out : W) (x : BitVec 128) :=
  (SelectBit.events base ++
    Accumulate.trace (base+0x139) (out + BitVec.ofNat 64 (16*x.ctz.toNat))) ++
    ClearBit.events base x

private theorem mapped {base : W} {m : Mem} (h : Kernel.image.In base m) :
    Accumulate.image.In (base+0x139) m := by
  intro k b hk
  have lt : k < Accumulate.image.bytes.length := (List.getElem?_eq_some_iff.mp hk).1
  have w : ((Kernel.code.drop 0x139).take Accumulate.image.bytes.length)[k]? = some b := by
    rw [Kernel.accumulate_bytes]; exact hk
  rw [List.getElem?_take, ite_eq_left lt, List.getElem?_drop] at w
  erw [Link.at_add]
  exact h _ _ w

structure Safe (base : W) (s : State) : Prop where
  code : Kernel.image.In base s.mem
  fits : base.toNat + 372 ≤ 2^64
  out : (s.reg 14).toNat + 2048 ≤ 2^64
  apart : Apart base 372 (s.reg 14) 2048

structure Preserved (s t : State) : Prop where
  regs : ClearBit.Frame s t
  mem : ∀ a, ¬ Within a (s.reg 14) 2048 → t.mem a = s.mem a

theorem Preserved.safe {s t : State} {base : W} (p : Preserved s t) (h : Safe base s) :
    Safe base t := by
  have out := p.regs 14 (by decide)
  refine ⟨?_, h.fits, by rw [out]; exact h.out, by rw [out]; exact h.apart⟩
  intro k b hk
  have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hk).1
  rw [Kernel.layout.1] at lt
  refine (p.mem _ ?_).trans (h.code k b hk)
  have sep := h.apart
  have fits := h.fits
  unfold Apart at sep
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

structure Step (base : W) (s t : State) : Prop extends Preserved s t where
  pc : t.rip = ClearBit.exitPC base (coordinate t)
  value : coordinate t = clear (coordinate s)
  row : ∀ j : Fin 128, weight t.mem (s.reg 14) j =
    if j.val = (coordinate s).ctz.toNat then
      Spec.F128.add (weight s.mem (s.reg 14) j) (contribution s) else weight s.mem (s.reg 14) j

theorem one (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (h : Safe base s) (pc : s.rip = base+0x120) (nz : coordinate s ≠ 0) :
    Scan.Runs bmi1 s u (events base (s.reg 14) (coordinate s)) (Step base s) := by
  let i := SelectBit.index s nz
  obtain ⟨v, select, a⟩ := SelectBit.correct bmi1 s u base h.code pc nz
  have slot : Accumulate.slot v = address (s.reg 14) i := by
    rw [Accumulate.slot, a.frame 14 (by decide), a.offset]; rfl
  have ptr : v.rip.toNat = base.toNat + 313 := by
    have := h.fits
    rw [a.pc, BitVec.toNat_add, show (0x139 : W).toNat = 313 by rfl]; omega
  have off := address_nat h.out i
  have code : Accumulate.image.In v.rip v.mem := by rw [a.pc,a.mem]; exact mapped h.code
  have fits := h.fits
  have sep := h.apart
  have out := h.out
  unfold Apart at sep
  obtain ⟨w, store, b⟩ := Accumulate.correct v (fun j => u (j+6)) code
    ⟨by change v.rip.toNat + 9 ≤ 2^64; omega, trivial⟩
    (by rw [slot]; omega)
    (by rw [slot]; change Apart v.rip 9 _ _; unfold Apart; omega)
  have frame : ∀ x, ¬ Within x (address (s.reg 14) i) 16 → w.mem x = s.mem x := by
    rw [← slot, ← a.mem]; exact b.frame
  have keep : Preserved s w := by
    constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨_,h12,h13,_,cf,zf,sf,ofl⟩ := hr
      rw [b.registers r (by simp [cf,zf,sf,ofl]), a.frame r (by simp [h12,h13,cf,zf,sf,ofl])]
    · intro x hx
      apply frame
      unfold Within at *
      omega
  have wp : w.rip = base+0x142 := by rw [b.exitPC,a.pc,BitVec.add_assoc]; rfl
  have eq : coordinate w = coordinate s := by
    rw [coordinate, b.registers 15 (by decide), b.registers 11 (by decide),
      a.frame 15 (by decide), a.frame 11 (by decide)]; rfl
  obtain ⟨t, tailRun, c⟩ := ClearBit.correct w (fun j => u (j+8)) base (keep.safe h).code wp
  rw [eq] at tailRun
  rw [slot, a.pc] at store
  refine ⟨t, ?_, ⟨fun r hr => (c.registers r hr).trans (keep.regs r hr),
    by rw [c.mem]; exact keep.mem⟩, c.pc, by rw [c.value,eq], ?_⟩
  · unfold events
    rw [List.length_append]
    have mappedV : Kernel.image.In base v.mem := by rw [a.mem]; exact h.code
    have writes := Scan.lift bmi1 mappedV store (Ordinary.accumulate base _ fits (by omega)
      (by unfold Apart; omega))
    have tailSteps := Scan.lift bmi1 (keep.safe h).code tailRun (Ordinary.clear base _)
    have r := Scan.append (Scan.append select writes) tailSteps
    exact r
  · intro j
    rw [c.mem]
    change weight w.mem (s.reg 14) j = if j.val = i.val then _ else _
    split
    · rename_i e
      obtain rfl := Fin.ext e
      have stored := b.stored
      rw [slot, a.mem, a.frame 9 (by decide), a.frame 10 (by decide)] at stored
      exact stored
    · rename_i ne
      have oj := address_nat out j
      have same (k : Nat) : w.mem.word (address (s.reg 14) j) 16 k =
          s.mem.word (address (s.reg 14) j) 16 k := by
        apply Abi.word_congr
        intro l _ hl
        apply frame
        rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, oj, off]
        omega
      rw [weight, weight, same, same]

/-- Every visit, including the last, performs a pair of read-modify-writes.
The last visit executes the extra jump back to the weight update. -/
def trace (base out : W) (x : BitVec 128) : List Event :=
  if _nz : x = 0 then [] else events base out x ++ trace base out (clear x)
termination_by x.toNat
decreasing_by exact ClearBit.decreases x _nz

structure Post (base : W) (s t : State) : Prop extends Preserved s t where
  pc : t.rip = base + 0x70
  empty : coordinate t = 0
  row : ∀ j : Fin 128, weight t.mem (s.reg 14) j =
    if (coordinate s).getLsbD j.val then
      Spec.F128.add (weight s.mem (s.reg 14) j) (contribution s) else weight s.mem (s.reg 14) j

/-- This version admits an empty mask at the loop exit. It permits induction
over the remaining mask without assuming a bound on the number of visits. -/
private theorem loop (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (h : Safe base s) (pc : s.rip = ClearBit.exitPC base (coordinate s)) :
    Scan.Runs bmi1 s u (trace base (s.reg 14) (coordinate s)) (Post base s) := by
  rw [trace]
  split
  · rename_i z
    rw [ClearBit.exitPC, ite_eq_left z] at pc
    refine ⟨s, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, pc, z, ?_⟩
    intro j
    simp [z]
  · rename_i nz
    rw [ClearBit.exitPC, ite_eq_right nz] at pc
    obtain ⟨v, first, p⟩ := one bmi1 s u base h pc nz
    have smaller : (coordinate v).toNat < (coordinate s).toNat := by
      rw [p.value]; exact ClearBit.decreases _ nz
    obtain ⟨t, rest, q⟩ := loop bmi1 v (fun k => u (k+(events base (s.reg 14) (coordinate s)).length))
      base (p.toPreserved.safe h) p.pc
    have ptr := p.regs 14 (by decide)
    have same : contribution v = contribution s := by
      rw [contribution, p.regs 9 (by decide), p.regs 10 (by decide)]; rfl
    rw [ptr, p.value] at rest
    refine ⟨t, ?_, ⟨fun r hr => (q.regs r hr).trans (p.regs r hr), ?_⟩, q.pc, q.empty, ?_⟩
    · rw [List.length_append]; exact Scan.append first rest
    · intro a out
      exact (q.mem a (by rw [ptr]; exact out)).trans (p.mem a out)
    · intro j
      have row := q.row j
      rw [ptr, same, p.value, ClearBit.bit _ nz, p.row] at row
      by_cases e : j.val = (coordinate s).ctz.toNat
      · simpa only [e, ite_true, Bool.false_eq_true, ite_false,
          BitVec.getLsbD_true_ctz_of_ne_zero nz] using row
      · simpa only [ite_eq_right e] using row
termination_by (coordinate s).toNat

/-- At the nonzero entry, XOR the contribution into exactly the entries
selected by the original mask. All other memory is unchanged. -/
theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (h : Safe base s) (pc : s.rip = base + 0x120) (nz : coordinate s ≠ 0) :
    Scan.Runs bmi1 s u (trace base (s.reg 14) (coordinate s)) (Post base s) :=
  loop bmi1 s u base h (by rw [ClearBit.exitPC, ite_eq_right nz]; exact pc)

end Hinoki.Coordinates
