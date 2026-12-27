import Hinoki.ClearBit
import Hinoki.Advance
import Machine.Scan

/-! Away from the two F3-prefixed scans, the ordinary interpreter suffices.
Check each event's instruction byte in the linked image. The memory XORs
and weight updates must also leave that image available to later fetches. -/
namespace Hinoki.Ordinary
open Isa Isa.Core Machine

def ordinary (k : W) := Kernel.image.bytes[k.toNat]?.any (· != 0xf3)

private theorem checked {base k : W} {e : Event} (pc : e.rip = base + k)
    (ok : ordinary k) (miss : Link.Misses Kernel.image base e) :
    Scan.Plain Kernel.image base e := by
  obtain ⟨b, hb, ne⟩ := (Option.any_eq_true _ _).mp ok
  refine ⟨⟨k.toNat, b, ?_, hb, ?_⟩, miss⟩
  · simp [pc]
  · exact bne_iff_ne.mp ne

theorem silent {base k : W} (ok : ordinary k) :
    Scan.Plain Kernel.image base (quiet (base + k)) :=
  checked rfl ok (fun impossible => by contradiction)

private theorem store {base p k q : W} (fits : base.toNat + 372 ≤ 2^64)
    (bound : p.toNat + 16 ≤ 2^64) (sep : Apart base 372 p 16)
    (limb : q = p ∨ q = p + 8) (ok : ordinary k) :
    Scan.Plain Kernel.image base (writeEvent (base + k) q) := by
  have len : Kernel.image.bytes.length = 372 := Kernel.layout.1
  have atBase : Kernel.image.At (fun _ => True) base := ⟨by rw [len]; exact fits, trivial⟩
  have high : (p + 8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : W).toNat = 8 by rfl]; omega
  refine checked rfl ok (Link.misses_of atBase (.inr (.inr ⟨p, 16,
    by rw [len]; exact sep, ?_, ?_, bound⟩)))
  · change p.toNat ≤ q.toNat
    rcases limb with rfl | rfl <;> omega
  · change q.toNat + 8 ≤ p.toNat + 16
    rcases limb with rfl | rfl <;> omega

theorem accumulate (base p : W) (fits : base.toNat + 372 ≤ 2^64)
    (bound : p.toNat + 16 ≤ 2^64) (sep : Apart base 372 p 16) :
    ∀ e ∈ Accumulate.trace (base + 0x139) p, Scan.Plain Kernel.image base e := by
  simp only [Accumulate.trace, BitVec.add_assoc, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨store fits bound sep (.inl rfl) (by decide +kernel),
    store fits bound sep (.inr rfl) (by decide +kernel)⟩

theorem advance (base p : W) (fits : base.toNat + 372 ≤ 2^64)
    (bound : p.toNat + 16 ≤ 2^64) (sep : Apart base 372 p 16) :
    ∀ e ∈ Advance.events base p, Scan.Plain Kernel.image base e := by
  simp only [Advance.events, trace, BitVec.add_assoc, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first
    | apply silent
    | apply store fits bound sep (.inr rfl)
    | apply store fits bound sep (.inl rfl)
    | apply And.intro
  all_goals decide +kernel

theorem clear (base : W) (x : BitVec 128) :
    ∀ e ∈ ClearBit.events base x, Scan.Plain Kernel.image base e := by
  change ∀ e ∈ [quiet (base+0x142), quiet (base+0x145), quiet (base+0x149),
      quiet (base+0x14c), quiet (base+0x150), quiet (base+0x153),
      quiet (base+0x156), quiet (base+0x159), quiet (base+0x15c)] ++
      (if ClearBit.clear x = 0 then [quiet (base+0x15e)] else []),
    Scan.Plain Kernel.image base e
  rw [List.forall_mem_append]
  constructor
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | apply silent | apply And.intro
    all_goals decide +kernel
  · split
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact silent (by decide +kernel)
    · exact List.forall_mem_nil _

end Hinoki.Ordinary
