import Callers.Hinoki.BinaryWeights.Arithmetic

/-! A finished chunk changes only the call scratch, the destination cursor
and a subrange of the slots. Preserve the capture and both inputs for
the next chunk. -/
namespace Callers.Hinoki.BinaryWeights
open Isa Isa.Core Machine Kernels.BinaryField.X86

variable {q : Config} {m m' : Mem} {dst len bit : Nat} {I : Image}

theorem Frame.stable (f : Frame q dst len m m') (h : Fixed q) (b : Bounds q bit len dst) :
    Stable q m m' := by
  intro a stack arr cursor
  have fit := b.slots
  have pos := b.positive
  refine f a stack ?_ cursor
  rw [Config.out,Within,h.slots.addr (by omega)]
  unfold Within at arr
  omega

theorem Stable.read (st : Stable q m m') {p : W} {n : Nat} (ro : ReadOnly q p n) {a : W}
    (ha : Within a p n) : m' a = m a := by
  obtain ⟨_,stack,arr,cursor⟩ := ro
  unfold Apart at stack arr cursor
  unfold Within at ha
  apply st <;> unfold Within <;> omega

theorem Stable.word (st : Stable q m m') {p : W} {n size : Nat} (ro : ReadOnly q p n)
    {a : W} (lo : p.toNat ≤ a.toNat) (hi : a.toNat+size ≤ p.toNat+n) :
    m'.word a size 0 = m.word a size 0 := by
  apply Abi.word_congr
  intro j _ hj
  have := ro.fits
  apply st.read ro
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

theorem Stable.header (st : Stable q m m') (h : Fixed q) (hdr : Header q m) : Header q m' := by
  have eq (x : W) (hx : x.toNat ≤ 32) : m'.word (q.sp+x) 8 0 = m.word (q.sp+x) 8 0 := by
    have := h.high
    apply st.word h.headerRO <;> rw [BitVec.toNat_add] <;> omega
  exact ⟨(eq _ (by decide)).trans hdr.mask,(eq _ (by decide)).trans hdr.rows,
    (eq _ (by decide)).trans hdr.cols,(eq _ (by decide)).trans hdr.shift,
    (st.word h.headerRO (Nat.le_refl _) (by omega)).trans hdr.ncols⟩

theorem Stable.inputs (st : Stable q m m') (h : Fixed q) (d : Inputs q m) : Inputs q m' := by
  have := h.vecRO.fits
  refine ⟨(st.word h.maskRO (Nat.le_refl _) (Nat.le_refl _)).trans d.mask,
    (st.word h.shiftRO (Nat.le_refl _) (Nat.le_refl _)).trans d.shift,
    (st.word h.vecRO ?_ ?_).trans d.slots,(st.word h.vecRO ?_ ?_).trans d.cap⟩
  all_goals simp only [BitVec.toNat_add,show (8 : W).toNat = 8 by rfl,
    show (16 : W).toNat = 16 by rfl] <;> omega

theorem Stable.product (st : Stable q m m') (h : Fixed q) {bit : Nat}
    (ok : q.col bit < q.ncols) : q.product m' bit = q.product m bit := by
  have load {p : W} {n i : Nat} (buf : Pcl.BufferOk p n) (ro : ReadOnly q p (16*n))
      (hi : i < n) : Single.loadElement m' (Pcl.ptr p i) = Single.loadElement m (Pcl.ptr p i) :=
    Pcl.load_eq (buf.limit hi) (fun _ ha => st.read ro (buf.inside hi ha))
  rw [Config.product,Config.src,Config.column,load h.rows h.rowsRO (q.row_lt _),
    load h.cols h.colsRO ok]
  rfl

theorem Stable.image (st : Stable q m m') (ro : ReadOnly q q.base I.bytes.length)
    (hm : I.In q.base m) : I.In q.base m' := by
  intro j x hx
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := ro.fits
  refine (st.read ro ?_).trans (hm j x hx)
  rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

variable {m'' : Mem}

theorem Frame.join {i j : Nat} (f : Frame q dst i m m') (g : Frame q (dst+i) j m' m'')
    (h : Fixed q) (fits : dst+i+j ≤ q.cap) (hi : 0 < i) (hj : 0 < j) :
    Frame q dst (i+j) m m'' := by
  intro a stack out cursor
  refine (g a stack ?_ cursor).trans (f a stack ?_ cursor)
  all_goals
    rw [Within,Config.out,h.slots.addr (by omega)] at out ⊢
    omega

theorem Frame.before {i j k : Nat} (g : Frame q (dst+i) j m' m'') (h : Fixed q)
    (fits : dst+i+j ≤ q.cap) (hk : k < i) (hj : 0 < j) :
    Single.loadElement m'' (q.out (dst+k)) = Single.loadElement m' (q.out (dst+k)) := by
  have inside : dst+k < q.cap := by omega
  apply Pcl.load_eq (h.slots.limit inside)
  intro a ha
  have st := h.slotsStack
  have sep := h.dstArray
  have arr := h.slots.inside inside ha
  unfold Apart at st sep
  unfold Within at arr
  rw [Within,h.slots.addr inside] at ha
  apply g a
  · unfold Within; omega
  · rw [Within,Config.out,h.slots.addr (by omega)]
    omega
  · unfold Within; omega

end Callers.Hinoki.BinaryWeights
