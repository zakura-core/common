import Isa.Bytes

/-! Place disjoint code images over an initial data memory, in increasing
address order. Used by the linked entry-state examples. -/
namespace Artifacts.HinokiSelfCheck.Example
open Isa Isa.Core

def place (I : Image) (b : W) (m : Mem) : Mem := fun a =>
  if a.toNat < b.toNat then m a else I.bytes[(a-b).toNat]?.getD (m a)

theorem mapped (I : Image) (b : W) (m : Mem) (fit : b.toNat + I.bytes.length ≤ 2^64) :
    I.In b (place I b m) := by
  intro k x hx
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  have ge : ¬ (b + BitVec.ofNat 64 k).toNat < b.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [place,ite_eq_right ge,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hx]
  rfl

theorem prior {I : Image} {b : W} {m : Mem} (J : Image) (c : W)
    (before : b.toNat + I.bytes.length ≤ c.toNat)
    (image : I.In b m) : I.In b (place J c m) := by
  intro k x hx
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  have lt : (b + BitVec.ofNat 64 k).toNat < c.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [place,ite_eq_left lt]
  exact image k x hx

theorem loaded {I : Image} {p : W} {m : Mem} (J : Image) (q : W)
    (fit : p.toNat + I.bytes.length ≤ 2^64)
    (apart : Apart p I.bytes.length q J.bytes.length) (hm : I.In p m) :
    I.In p (place J q m) := by
  rcases apart with h|h
  · exact prior J q h hm
  intro j x hx
  have := (List.getElem?_eq_some_iff.mp hx).1
  have ge : ¬ (p+BitVec.ofNat 64 j).toNat < q.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have miss : J.bytes.length ≤ (p+BitVec.ofNat 64 j-q).toNat := by
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  rw [place,ite_eq_right ge,List.getElem?_eq_none miss]
  exact hm j x hx

end Artifacts.HinokiSelfCheck.Example
