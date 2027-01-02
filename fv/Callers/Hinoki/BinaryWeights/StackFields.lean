import Callers.Hinoki.BinaryWeights.Basic
import Callers.Hinoki.BinaryWeights.StackStart
import Callers.Hinoki.NovelBasis.StartSeed

/-! Captured pointers and counts are read from an eight-word closure.
The five stack stores initialize all forty bytes of the local frame. -/
namespace Callers.Hinoki.BinaryWeights.Stack
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis

structure Fields (q : Config) (obj : W) (m : Mem) : Prop where
  mask : m.word (obj+0) 8 0 = q.mask
  rows : m.word (obj+8) 8 0 = q.rows
  nrows : m.word (obj+16) 8 0 = BitVec.ofNat 64 q.nrows
  cols : m.word (obj+24) 8 0 = q.cols
  ncols : m.word (obj+32) 8 0 = BitVec.ofNat 64 q.ncols
  shift : m.word (obj+40) 8 0 = q.shift
  vec : m.word (obj+48) 8 0 = q.vec
  dst : m.word (obj+56) 8 0 = q.dst

variable {I : Image} {s t : State} {q : Config} {obj : W} {m : Mem}

def Locals (sp : W) (m m' : Mem) := ∀ a, ¬ Within a sp 88 → m' a = m a

theorem localsSaved {b sp : W} (r : Room I b sp) (s : State) :
    Locals sp s.mem (saves s sp) := by
  intro a out
  apply NovelBasis.Stack.saves_outside r.space.fits
  have := r.below
  have := r.high
  rw [Within,BitVec.toNat_add,show (72 : W).toNat = 72 by rfl]
  unfold Within at out
  omega

theorem fields (f : Fields q obj s.mem) (frame : Locals q.sp s.mem m)
    (fit : obj.toNat+64 ≤ 2^64) (sep : Apart obj 64 q.sp 88) : Fields q obj m := by
  have read (d : W) (h : d.toNat ≤ 56) :
      m.word (obj+d) 8 0 = s.mem.word (obj+d) 8 0 := by
    apply Abi.word_congr
    intro j hj _
    apply frame
    unfold Apart at sep
    simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  constructor
  all_goals rw [read _ (by decide)]
  · exact f.mask
  · exact f.rows
  · exact f.nrows
  · exact f.cols
  · exact f.ncols
  · exact f.shift
  · exact f.vec
  · exact f.dst

theorem Locals.image (frame : Locals q.sp s.mem m) (r : Room I q.base q.sp)
    (hm : I.In q.base s.mem) : I.In q.base m := by
  intro j x hx
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := r.code
  have := r.below
  have sep := r.sep
  unfold Apart at sep
  refine (frame _ ?_).trans (hm j x hx)
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def write (m : Mem) (sp : W) (d : Nat) (v : W) := m.write (sp+BitVec.ofNat 64 d) 8 [v]

theorem Locals.store (frame : Locals q.sp s.mem m) (r : Room I q.base q.sp)
    {d : Nat} (hd : d ≤ 32) (v : W) : Locals q.sp s.mem (write m q.sp d v) := by
  intro a out
  refine (SliceGuard.write_out _ _ _ _ ?_ ?_).trans (frame a out)
  all_goals
    have := r.high
    simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat] at out ⊢
    omega

def setupMem (q : Config) (m : Mem) :=
  write (write (write (write (write m q.sp 32 q.mask) q.sp 16 q.rows) q.sp 24 q.shift)
    q.sp 0 (BitVec.ofNat 64 q.ncols)) q.sp 8 q.cols

theorem header (r : Room I q.base q.sp) (m : Mem) : Header q (setupMem q m) := by
  have other (m : Mem) (i j : Nat) (hi : i ≤ 32) (hj : j ≤ 32) (sep : i+8 ≤ j ∨ j+8 ≤ i) (x : W) :
      (write m q.sp i x).word (q.sp+BitVec.ofNat 64 j) 8 0 = m.word (q.sp+BitVec.ofNat 64 j) 8 0 := by
    have e := NovelBasis.Stack.read_other (m := m) (i := 32+i) (j := 32+j)
      r.space.fits (by omega) (by omega) (by omega) x
    rwa [NovelBasis.Stack.write,shifted,shifted] at e
  have same (m : Mem) (i : Nat) (x : W) :
      (write m q.sp i x).word (q.sp+BitVec.ofNat 64 i) 8 0 = x :=
    NovelBasis.Stack.read_same _ _ _
  refine ⟨?_,?_,same _ _ _,?_,?_⟩
  · change (setupMem q m).word (q.sp+BitVec.ofNat 64 32) 8 0 = _
    simp (disch := decide) only [setupMem,other,same]
  · change (setupMem q m).word (q.sp+BitVec.ofNat 64 16) 8 0 = _
    simp (disch := decide) only [setupMem,other,same]
  · change (setupMem q m).word (q.sp+BitVec.ofNat 64 24) 8 0 = _
    simp (disch := decide) only [setupMem,other,same]
  · have e : (setupMem q m).word (q.sp+BitVec.ofNat 64 0) 8 0 = BitVec.ofNat 64 q.ncols := by
      simp (disch := decide) only [setupMem,other,same]
    rwa [show q.sp + BitVec.ofNat 64 0 = q.sp from BitVec.add_zero _] at e

theorem setupSaved (r : Room I q.base q.sp) (s : State) (a : W) (inside : Within a (q.sp+40) 56) :
    setupMem q (saves s q.sp) a = saves s q.sp a := by
  have := r.high
  have h (m : Mem) {i : Nat} (hi : i ≤ 32) (v : W) : write m q.sp i v a = m a := by
    apply SliceGuard.write_out
    all_goals simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (40 : W).toNat = 40 by rfl] at inside ⊢
    all_goals omega
  unfold setupMem
  repeat' rw [h _ (by decide)]

end Callers.Hinoki.BinaryWeights.Stack
