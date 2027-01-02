import Callers.Hinoki.NovelBasis.X86

/-! Interpret the live array relative to its first element. The view
is zero beyond its capacity so it never reads wrapped addresses or
exposes the callee's stack writes. -/
namespace Callers.Hinoki.NovelBasis.X86
open Isa Isa.Core Spec.F128 Kernels.BinaryField.X86

def view (p : W) (cap : Nat) (m : Mem) : Buffer := fun i =>
  if i < cap then Single.loadElement m (Pcl.ptr p i) else 0

variable {p sp b : W} {cap n : Nat} {m m' m'' : Mem} {a : Element} {z : State}

theorem Frame.weaken (f : Frame p sp n m m') (le : n ≤ cap) : Frame p sp cap m m' := by
  intro x stack out
  apply f x stack
  unfold Within at out ⊢
  omega

theorem Frame.trans (f : Frame p sp n m m') (g : Frame p sp n m' m'') :
    Frame p sp n m m'' := fun x hs ha => (g x hs ha).trans (f x hs ha)

theorem seed (layout : Layout p sp cap) (nonempty : 0 < cap) (m : Mem) (weight : Element) :
    view p cap (Single.storeElement m p weight) =
      (fun i => if i = 0 then weight else view p cap m i) ∧
    Frame p sp 1 m (Single.storeElement m p weight) := by
  have fits : p.toNat + 16 ≤ 2^64 := by
    have := layout.array.fits
    omega
  constructor
  · funext i
    by_cases zero : i = 0
    · subst i
      have ptr : Pcl.ptr p 0 = p := BitVec.add_zero _
      simp only [view,ite_eq_left nonempty,ptr,Single.load_store,ite_true]
    rw [ite_eq_right zero,view,view]
    split
    · rename_i below
      apply Pcl.load_eq (layout.array.limit below)
      intro x hx
      apply Single.store_out _ _ _ _ fits
      rw [Within,layout.array.addr below] at hx
      unfold Within
      omega
    · rfl
  · exact fun x _ out => Single.store_out _ _ _ x fits out

private theorem shift (p : W) (n j : Nat) : Pcl.ptr (Pcl.ptr p n) j = Pcl.ptr p (n+j) := by
  simp only [Pcl.ptr,Pcl.offset,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

/-- Refine a call into the bounded element view of the whole allocation.
In particular the unchanged part includes every previously computed slot
and the part of the allocation still reserved for later stages. -/
theorem refineCall (layout : Layout p sp cap) (pos : 0 < n) (fits : n+n ≤ cap)
    (post : Post (entry b p sp n a m) z) :
    Spec.F128.MulScalarInto 0 n n a (view p cap m) (view p cap z.mem) ∧
    Frame p sp (n+n) m z.mem := by
  have dst := layout.array.addr (show n < cap by omega)
  have len : (BitVec.ofNat 64 n).toNat = n :=
    Nat.mod_eq_of_lt (layout.split pos fits).lt
  have frame (x : W) (hs : ¬ Within x (sp-24) 24) (hd : ¬ Within x (Pcl.ptr p n) (16*n)) :
      z.mem x = m x := by
    apply post.frame x hs
    change ¬ Within x (Pcl.ptr p n) (16*(BitVec.ofNat 64 n).toNat)
    rw [len]; exact hd
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    have h := post.result j (show j < (BitVec.ofNat 64 n).toNat by rw [len]; exact hj)
    change Single.loadElement z.mem (Pcl.ptr (Pcl.ptr p n) j) =
      mul (Single.loadElement m (Pcl.ptr p j)) (a.extractLsb' 64 64 ++ a.extractLsb' 0 64) at h
    rw [shift,BitVec.extractLsb'_append_extractLsb'] at h
    rw [Nat.zero_add,view,view,ite_eq_left (show n+j < cap by omega),
      ite_eq_left (show j < cap by omega)]
    exact h
  · intro j hj
    rw [view,view]
    split
    · rename_i lt
      apply Pcl.load_eq (layout.array.limit lt)
      intro x hx
      have sep := layout.stack
      unfold Apart at sep
      rw [Within,layout.array.addr lt] at hx
      apply frame
      all_goals unfold Within; omega
    · rfl
  · intro x hs out
    apply frame x hs
    unfold Within at out
    rw [Within,dst]
    omega

end Callers.Hinoki.NovelBasis.X86
