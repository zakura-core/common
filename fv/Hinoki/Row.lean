import Hinoki.MulByX

/-! Caller obligation for trace_packing::accumulate_shifted. Its local copy
of the 128 weights occupies 2048 bytes starting at the adjusted RSP. -/
namespace Hinoki
open Isa Isa.Core Machine

def address (sp : W) (i : Fin 128) := sp + BitVec.ofNat 64 (16 * i.val)

def weight (m : Mem) (sp : W) (i : Fin 128) :=
  m.word (address sp i) 16 1 ++ m.word (address sp i) 16 0

private theorem address_nat {sp : W} (fits : sp.toNat + 2048 ≤ 2^64) (i : Fin 128) :
    (address sp i).toNat = sp.toNat + 16 * i.val := by
  rw [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Conditional loop step. The caller still has to establish the stack layout,
the scaled index in R8 and the loaded limbs across the coordinate loop. -/
theorem update_weight (s : State) (u : Choices) (i : Fin 128)
    (mapped : image.In s.rip s.mem) (fits : image.At (fun _ => True) s.rip)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (apart : Apart s.rip code.length (s.reg 4) 2048)
    (index : s.reg 8 = BitVec.ofNat 64 (16 * i.val))
    (loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i) :
    ∃ t, runM X86.fetch .standard 9 u s = some (t, trace s.rip (address (s.reg 4) i)) ∧
      Post s.rip s t ∧ t.reg 4 = s.reg 4 ∧
      ∀ j, weight t.mem (t.reg 4) j =
        if j = i then Spec.F128.mulByX (weight s.mem (s.reg 4) i)
        else weight s.mem (s.reg 4) j := by
  have slot_eq : slot s = address (s.reg 4) i := by
    rw [slot, index, BitVec.add_comm]; rfl
  have hi := address_nat stack i
  have bound : (slot s).toNat + 16 ≤ 2^64 := by rw [slot_eq]; omega
  have sep : Apart s.rip code.length (slot s) 16 := by
    rw [slot_eq]; unfold Apart at *; omega
  obtain ⟨t, run, post⟩ := mulByX_correct s u mapped fits bound sep
  have sp : t.reg 4 = s.reg 4 := post.registers 4 (by decide)
  rw [slot_eq] at run
  refine ⟨t, run, post, sp, ?_⟩
  intro j
  rw [sp]
  split
  · rename_i eq
    subst j
    have h := post.stored
    rw [slot_eq, loaded] at h
    exact h
  · rename_i ne
    have hj := address_nat stack j
    have different : j.val ≠ i.val := fun h => ne (Fin.ext h)
    have unchanged (k : Nat) : t.mem.word (address (s.reg 4) j) 16 k =
        s.mem.word (address (s.reg 4) j) 16 k := by
      apply Abi.word_congr
      intro b _ hb
      apply post.frame
      rw [slot_eq]
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hj]
      omega
    rw [weight, weight, unchanged, unchanged]

end Hinoki
