import Callers.Hinoki.BinaryWeights.Basic

/-! The closure takes a positive chunk ending at the current row boundary
or at the end of the supplied run. This ensures strict progress. -/
namespace Callers.Hinoki.BinaryWeights
open Isa Isa.Core Machine Kernels.BinaryField.X86

abbrev word := BitVec.ofNat 64

variable {q : Config} {bit len dst : Nat}

theorem Config.row_lt (q : Config) (bit : Nat) : q.row bit < q.nrows :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem Bounds.col_lt (b : Bounds q bit len dst) : q.col bit < q.ncols := by
  rw [Config.col,Nat.div_lt_iff_lt_mul (show 0 < q.nrows from Nat.two_pow_pos _),Nat.mul_comm q.ncols]
  exact Nat.lt_of_lt_of_le (by have := b.positive; omega) b.cols

theorem Bounds.progress (b : Bounds q bit len dst) : 0 < q.count bit len := by
  have := b.positive
  have := q.row_lt bit
  unfold Config.count; omega

theorem Fixed.smallRows (h : Fixed q) : q.nrows < 2^64 := by
  have := h.rows.fits; omega

theorem Fixed.smallCap (h : Fixed q) : q.cap < 2^64 := by
  have := h.slots.fits; omega

theorem Fixed.smallCols (h : Fixed q) : q.ncols < 2^64 := by
  have := h.cols.fits; omega

theorem ofSub {x y : Nat} (le : y ≤ x) (lt : x < 2^64) :
    word x - word y = word (x-y) := by
  rw [BitVec.toNat_eq,BitVec.toNat_sub]
  simp only [word,BitVec.toNat_ofNat]
  omega

theorem scaleEq (p : W) (i : Nat) : (word i <<< (4 : Nat)) + p = Pcl.ptr p i := by
  rw [BitVec.add_comm,Pcl.ptr]
  congr 1
  rw [Pcl.offset,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mul_comm,Nat.mul_mod_mod]

theorem rowEq (h : Fixed q) (b : Bounds q bit len dst) :
    word (q.nrows-1) &&& word bit = word (q.row bit) := by
  have h1 := h.smallRows
  have h2 := b.fits
  have h3 := q.row_lt bit
  rw [BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show q.nrows-1 < 2^64 by omega), Nat.mod_eq_of_lt (show bit < 2^64 by omega),
    Nat.mod_eq_of_lt (show q.row bit < 2^64 by omega),Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem colEq (h : Fixed q) (b : Bounds q bit len dst) :
    Op.shr.eval (word bit) (W.ext (W.ext (word q.log) 0 32) 0 6) 0 = word (q.col bit) := by
  have small := h.small
  have fits := b.fits
  have ext (k : Nat) (hk : q.log < 2^k) : W.ext (word q.log) 0 k = word q.log := by
    rw [W.ext,Nat.shiftRight_zero,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q.log < 2^64 by omega),
      Nat.mod_eq_of_lt hk]
  have col := b.col_lt
  have cap := h.smallCols
  rw [ext 32 (by omega),ext 6 (by omega),Op.eval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    ite_eq_left small,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

def borrow (x y : W) := (Op.borrow 64).eval x y 0

private theorem borrowEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    borrow (word x) (word y) = W.ofBool (decide (x < y)) := by
  simp [borrow,Op.eval,word,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem countEq (h : Fixed q) (b : Bounds q bit len dst) :
    let left := word q.nrows - word (q.row bit)
    Op.mux.eval (Op.eqz.eval (borrow left (word len)) 0 0) (word len) left =
      word (q.count bit len) := by
  have row := q.row_lt bit
  have sm := h.smallRows
  have fit := b.fits
  dsimp only
  rw [ofSub (by omega) sm,borrowEq (by omega) (by omega),Config.count]
  by_cases lt : q.nrows - q.row bit < len
  · rw [decide_eq_true lt,Nat.min_eq_left (by omega)]; rfl
  · rw [decide_eq_false lt,Nat.min_eq_right (by omega)]; rfl

theorem columnOk (h : Fixed q) (b : Bounds q bit len dst) :
    Op.eqz.eval (borrow (word (q.col bit)) (word q.ncols)) 0 0 = 0 := by
  rw [borrowEq (Nat.lt_trans b.col_lt h.smallCols) h.smallCols,decide_eq_true b.col_lt]
  rfl

theorem noCarry {x y : Nat} (lt : x+y < 2^64) :
    (Op.carry 64).eval (word x) (word y) 0 = 0 := by
  simp [Op.eval,W.ofBool,word]
  omega

theorem notAbove {x y n : Nat} (le : x+y ≤ n) (lt : n < 2^64) :
    let a := word x + word y
    Op.eqz.eval (borrow a (word n) ||| W.ofBool (decide (a-word n = 0))) 0 0 = 0 := by
  dsimp only
  rw [← BitVec.ofNat_add,borrowEq (by omega) lt]
  rcases Nat.lt_or_eq_of_le le with l|e
  · rw [decide_eq_true l]
    generalize decide (_ - _ = (0 : W)) = v
    cases v <;> rfl
  · subst n
    rw [BitVec.sub_self]
    simp [Op.eval,W.ofBool]

theorem sameCol {j : Nat} (lt : j < q.count bit len) :
    q.row (bit+j) = q.row bit + j ∧ q.col (bit+j) = q.col bit := by
  have h : q.row bit + q.nrows * q.col bit = bit := Nat.mod_add_div _ _
  unfold Config.count at lt
  have right : q.row bit+j < q.nrows := by omega
  constructor
  · exact (Nat.mod_add_mod bit q.nrows j).symm.trans (Nat.mod_eq_of_lt right)
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]; omega

theorem shifted (p : W) (i j : Nat) : Pcl.ptr (Pcl.ptr p i) j = Pcl.ptr p (i+j) := by
  simp only [Pcl.ptr,Pcl.offset,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

end Callers.Hinoki.BinaryWeights
