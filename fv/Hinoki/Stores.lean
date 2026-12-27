import Hinoki.Decode

namespace Hinoki
open Isa Isa.Core Machine

def writeEvent (pc p : W) : Event := ⟨pc, p, 8, true, []⟩

/-- A high-limb store must preserve the instruction bytes for the low-limb store. -/
theorem store_preserves {m : Mem} {base p : W}
    (hm : image.In base m) (hb : image.At (fun _ => True) base)
    (bound : p.toNat + 16 ≤ 2^64) (sep : Apart base code.length p 16) (hi : W) :
    image.In base (m.write (p + 8) 8 [hi]) := by
  have ha : (p + 8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add]; change (p.toNat + 8) % _ = _; omega
  have safe : Link.Misses image base (writeEvent 0 (p+8)) :=
    Link.misses_of hb (.inr (.inr ⟨p, 16, sep, by change _ ≤ (p+8).toNat; omega,
      by change (p+8).toNat + 8 ≤ _; omega, bound⟩))
  intro k b hk
  exact (ite_eq_right (safe rfl k (List.getElem?_eq_some_iff.mp hk).1)).trans (hm k b hk)

def put (m : Mem) (p lo hi : W) : Mem :=
  (m.write (p+8) 8 [hi]).write p 8 [lo]

theorem put_frame (m : Mem) (p lo hi a : W) (h : ¬ Within a p 16)
    (bound : p.toNat + 16 ≤ 2^64) : put m p lo hi a = m a := by
  have ha : (p + 8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add]; change (p.toNat + 8) % _ = _; omega
  unfold Within at h
  unfold put Mem.write
  rw [ite_eq_right (by rw [BitVec.toNat_sub]; omega), ite_eq_right (by rw [BitVec.toNat_sub, ha]; omega)]

/-- Re-reading the two little-endian limbs gives exactly the stored value. -/
theorem put_read (m : Mem) (p lo hi : W) :
    (put m p lo hi).word p 16 1 ++ (put m p lo hi).word p 16 0 = hi ++ lo := by
  suffices h : (put m p lo hi).word p 16 1 = hi ∧ (put m p lo hi).word p 16 0 = lo by
    rw [h.1, h.2]
  constructor
  · apply Abi.eq_of_bytes
    intro j hj
    rw [← Abi.word_byte _ _ _ _ _ hj (by omega)]
    have e : p + BitVec.ofNat 64 (8 * 1 + j) - p = BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have f : p + BitVec.ofNat 64 (8 * 1 + j) - (p+8) = BitVec.ofNat 64 j := by
      rw [← Abi.add_ofNat, BitVec.add_comm _ (BitVec.ofNat 64 j)]
      exact BitVec.add_sub_cancel _ _
    simp only [put, Mem.write, e, f, BitVec.toNat_ofNat]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  · apply Abi.eq_of_bytes
    intro j hj
    rw [← Abi.word_byte _ _ _ _ _ hj (by omega)]
    have e : p + BitVec.ofNat 64 (8 * 0 + j) - p = BitVec.ofNat 64 j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, Nat.zero_add]
    simp only [put, Mem.write, e, BitVec.toNat_ofNat]
    rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)]

theorem stores {s : State} {base : W} {u : Choices} {P : State → Prop}
    (pc : s.rip = base + 27) (hm : image.In base s.mem)
    (hb : image.At (fun _ => True) base)
    (bound : (s.reg 8).toNat + 16 ≤ 2^64) (sep : Apart base code.length (s.reg 8) 16)
    (post : P ⟨s.reg, put s.mem (s.reg 8) (s.reg 6) (s.reg 9), base + 34⟩) :
    Runs s u [writeEvent (base+27) (s.reg 8+8), writeEvent (base+31) (s.reg 8)] P := by
  let t : State := ⟨s.reg, s.mem.write (s.reg 8+8) 8 [s.reg 9], base+31⟩
  apply cons (t := t)
  · rw [stepAt rfl high hm pc]
    simp only [store, Micro.step, Nat.mod_one, List.map_nil, List.all_nil,
      List.append_nil, setAll, List.map_cons, E.add, E.op2, E.c,
      E.reg, E.eval, Src.eval, Op.eval, List.isEmpty, pc]
    <;> rfl
  apply cons (t := ⟨s.reg, put s.mem (s.reg 8) (s.reg 6) (s.reg 9), base+34⟩)
  · have ht : image.In base t.mem := store_preserves hm hb bound sep _
    rw [stepAt rfl low ht rfl]
    simp only [store, Micro.step, Nat.mod_one, List.map_nil, List.all_nil,
      List.append_nil, setAll, List.map_cons, E.add, E.op2, E.c,
      E.reg, E.eval, Src.eval, Op.eval, List.isEmpty]
    have hz : t.reg 8 + (0 : W) = s.reg 8 := BitVec.add_zero _
    erw [hz]
    rfl
  exact ⟨_, rfl, post⟩

end Hinoki
