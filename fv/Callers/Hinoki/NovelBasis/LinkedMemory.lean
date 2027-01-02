import Callers.Hinoki.NovelBasis.Linked

namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField.X86

/-- The loop writes its 32-byte spill area and the 32 bytes below RSP
for the return address and the callee's frame. The slots in between
contain the loop limits and reduction constant. -/
def Stable (q : Config) (m : Mem) :=
  ∀ a, ¬ Within a (q.sp-32) 32 → ¬ Within a (q.sp+32) 32 →
    ¬ Within a q.p (16*q.cap) → m a = q.initial a

def Carried (s t : State) := ∀ r : Loc, r ∈ [3,4,5,12,13,14,15,Loc.mxcsr] →
  t.reg r = s.reg r

variable {I : Image} {q : Config} {i : Nat} {m m' : Mem} {s t : State}

theorem Registers.move (r : Registers q i s) (k : Carried s t) : Registers q i t := by
  refine ⟨(k 4 (by decide)).trans r.stack,(k _ ?_).trans r.limit,(k _ ?_).trans r.index,
    (k 15 (by decide)).trans r.offset,(k 14 (by decide)).trans r.norm,
    (k 3 (by decide)).trans r.table,(k _ (by decide)).trans r.mxcsr⟩
  all_goals first | unfold Config.limit | unfold Config.index
  all_goals split <;> decide

theorem Safe.fit (_h : Safe I q) (lt : i < q.log) : 2^i + 2^i ≤ q.cap :=
  by
    have le := Nat.pow_le_pow_right (n := 2) (by decide) lt
    rw [Nat.pow_succ] at le
    unfold Config.cap
    omega

theorem Safe.layout (h : Safe I q) : X86.Layout q.p (q.sp-8) q.cap := by
  refine ⟨h.array,?_⟩
  have sep := h.stack
  unfold Apart at sep ⊢
  rw [BitVec.sub_sub,show (8 : W)+24 = 32 by decide]
  omega

theorem Safe.factorStack (h : Safe I q) : Factor.Stack I q.base q.sp := by
  have hi := h.high
  have lo := h.low
  have sep := h.codeStack
  refine ⟨h.code,h.align,by omega,?_⟩
  unfold Apart at sep ⊢
  rw [BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl] at sep
  omega

theorem Stable.frame (st : Stable q m) (h : Safe I q) : Frame q m := by
  intro a hs ho
  have lo := h.low
  have hi := h.high
  apply st a _ _ ho
  all_goals simp only [Within,BitVec.toNat_add,BitVec.toNat_sub,
    show (32 : W).toNat = 32 by rfl] at hs ⊢
  all_goals omega

theorem Frame.image {J : Image} {b : W} (f : Frame q m) (image : J.In b q.initial)
    (fit : b.toNat+J.bytes.length ≤ 2^64) (stack : Apart b J.bytes.length (q.sp-32) 96)
    (array : Apart b J.bytes.length q.p (16*q.cap)) : J.In b m := by
  intro j x hx
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  unfold Apart at stack array
  rw [f _,image j x hx]
  all_goals rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

theorem Stable.image (st : Stable q m) (h : Safe I q) : I.In q.base m :=
  (st.frame h).image h.image h.code h.codeStack h.codeArray

theorem Frame.word {b : W} (f : Frame q m)
    (fit : b.toNat+8 ≤ 2^64) (stack : Apart b 8 (q.sp-32) 96)
    (array : Apart b 8 q.p (16*q.cap)) : m.word b 8 0 = q.initial.word b 8 0 := by
  apply Abi.word_congr
  intro j hj _
  unfold Apart at stack array
  apply f <;> rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem Frame.table {p : W} (f : Frame q m) (ok : Pcl.BufferOk p q.log)
    (stack : Apart p (16*q.log) (q.sp-32) 96) (array : Apart p (16*q.log) q.p (16*q.cap))
    (lt : i < q.log) :
    Single.loadElement m (Pcl.ptr p i) = Single.loadElement q.initial (Pcl.ptr p i) := by
  apply Pcl.load_eq (ok.limit lt)
  intro a ha
  have inside := ok.inside lt ha
  unfold Apart at stack array
  unfold Within at inside
  apply f <;> unfold Within <;> omega

theorem Stable.slot (st : Stable q m) (h : Safe I q) {d : W} {size : Nat}
    (pos : d.toNat ≤ 24 ∨ d.toNat = 128 ∨ d.toNat = 136) :
    m.word (q.sp+d) size 0 = q.initial.word (q.sp+d) size 0 := by
  apply Abi.word_congr
  intro j hj _
  have low := h.low
  have high := h.high
  have sep := h.stack
  unfold Apart at sep
  apply st
  all_goals simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_sub,
    show (32 : W).toNat = 32 by rfl] at sep ⊢
  all_goals omega

theorem Stable.top (st : Stable q m) (h : Safe I q) :
    m.word q.sp 8 0 = q.initial.word q.sp 8 0 := by
  have eq := st.slot h (d := 0) (size := 8) (by decide)
  rwa [show q.sp + 0 = q.sp by exact BitVec.add_zero _] at eq

theorem Safe.away (h : Safe I q) (a : W) (ha : Within a q.p (16*q.cap)) :
    ¬ Within a (q.sp-32) 32 ∧ ¬ Within a (q.sp+32) 32 := by
  have low := h.low
  have high := h.high
  have sep := h.stack
  unfold Apart at sep
  simp only [Within,BitVec.toNat_add,BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl] at sep ha ⊢
  omega

theorem view_eq (h : Safe I q) (same : ∀ a, Within a q.p (16*q.cap) → m' a = m a) :
    X86.view q.p q.cap m' = X86.view q.p q.cap m := by
  funext j
  unfold X86.view
  split
  · rename_i lt
    apply Pcl.load_eq (h.array.limit lt)
    exact fun a ha => same a (h.array.inside lt ha)
  · rfl

end Callers.Hinoki.NovelBasis.Linked
