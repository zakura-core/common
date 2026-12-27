import Spec.BasisData
import Hinoki.Rows

/-! The read-only TraceBasis object consists of 128 dual elements followed
by a 128-bit trace mask. Each row of the ELF comparison is 16 raw bytes.
The same encoding determines the CPU model's two little-endian loads. -/
namespace Hinoki.Basis
open Isa Isa.Core Spec.F128

def element (i : Nat) : Element :=
  if h : i < 128 then Spec.Basis.dual ⟨i,h⟩ else Spec.Basis.traceMask

def limbs (x : Element) : List W := [x.extractLsb' 0 64, x.extractLsb' 64 64]

def bytes (i : Nat) : List Byte := (List.range 16).map (byteOf (limbs (element i)))

def image : List (List Byte) := (List.range 129).map bytes

def Mapped (p : W) (m : Mem) : Prop :=
  ∀ i, i < 129 → m.bytes (p + BitVec.ofNat 64 (16 * i)) 16 = bytes i

def snapshot (p : W) (m : Mem) :=
  (List.range 129).map fun i => m.bytes (p + BitVec.ofNat 64 (16 * i)) 16

theorem mapped_iff {m : Mem} {p : W} : snapshot p m = image ↔ Mapped p m := by
  simp only [snapshot, image, List.map_inj_left, List.mem_range, Mapped]

theorem read {m : Mem} {p : W} (h : Mapped p m) (i : Nat) (hi : i < 129) :
    let a := p + BitVec.ofNat 64 (16 * i)
    m.word a 16 1 ++ m.word a 16 0 = element i := by
  let a := p + BitVec.ofNat 64 (16 * i)
  have atByte (j : Nat) (hj : j < 16) :
      m (a + BitVec.ofNat 64 j) = byteOf (limbs (element i)) j := by
    have eq := congrArg (fun l : List Byte => l[j]?) (h i hi)
    simpa only [Mem.bytes, bytes, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.some.injEq] using eq
  have word (k : Nat) (hk : k < 2) :
      m.word a 16 k = (limbs (element i)).getD k 0 := by
    apply Abi.eq_of_bytes
    intro j hj
    rw [← Abi.word_byte m a 16 k j hj (by omega), atByte _ (by omega), Abi.byteOf_cell,
      show (8*k+j)/8 = k by omega, show (8*k+j)%8 = j by omega]
  change m.word a 16 1 ++ m.word a 16 0 = element i
  rw [word 1 (by decide), word 0 (by decide)]
  exact BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)

theorem view_eq {m : Mem} {p : W} (h : Mapped p m) : view m p = Spec.Basis.dual := by
  funext i
  have eq := read h i.val (by omega)
  rw [element, dite_eq_left i.isLt] at eq
  exact eq

theorem mask_eq {m : Mem} {p : W} (h : Mapped p m) :
    m.word (p + 2048) 16 1 ++ m.word (p + 2048) 16 0 = Spec.Basis.traceMask :=
  read h 128 (by decide)

end Hinoki.Basis
