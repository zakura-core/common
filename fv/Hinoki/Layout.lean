import Hinoki.Rows
import Hinoki.Coordinates

namespace Hinoki
open Isa Isa.Core Spec.TracePacking

/-- Read-only 128-element source with all writes confined to two other arrays. -/
structure Input (s : State) (p : W) : Prop where
  fits : p.toNat + 2048 ≤ 2^64
  aligned : p.toNat % 16 = 0
  stack : Apart p 2048 (s.reg 4) 2048
  values : Apart p 2048 (s.reg 14) 2048

structure Layout (base : W) (s : State) : Prop where
  safe : Coordinates.Safe base s
  stack : (s.reg 4).toNat + 2048 ≤ 2^64
  code : Apart base 372 (s.reg 4) 2048
  sep : Apart (s.reg 4) 2048 (s.reg 14) 2048
  basis : Input s (s.reg 1)
  slices : Input s (s.reg 3)
  poly : s.reg (.v 0 0) = 0x87

structure Stable (base : W) (s t : State) : Prop where
  sp : t.reg 4 = s.reg 4
  values : t.reg 14 = s.reg 14
  basis : t.reg 1 = s.reg 1
  slices : t.reg 3 = s.reg 3
  poly : t.reg (.v 0 0) = s.reg (.v 0 0)
  bp : t.reg 5 = s.reg 5
  mx : t.reg .mxcsr = s.reg .mxcsr
  code : Kernel.image.In base t.mem
  frame : ∀ a, ¬ Within a (s.reg 4) 2048 → ¬ Within a (s.reg 14) 2048 → t.mem a = s.mem a

namespace Stable
variable {base : W} {s t v : State}

theorem trans (h : Stable base s t) (k : Stable base t v) : Stable base s v := by
  refine ⟨k.sp.trans h.sp, k.values.trans h.values, k.basis.trans h.basis,
    k.slices.trans h.slices, k.poly.trans h.poly, k.bp.trans h.bp, k.mx.trans h.mx, k.code, ?_⟩
  intro a ns nv
  exact (k.frame a (by rw [h.sp]; exact ns) (by rw [h.values]; exact nv)).trans (h.frame a ns nv)

theorem layout (h : Stable base s t) (l : Layout base s) : Layout base t := by
  have keep (p : W) (i : Input s p) : Input t p :=
    ⟨i.fits, i.aligned, by rw [h.sp]; exact i.stack, by rw [h.values]; exact i.values⟩
  exact ⟨⟨h.code, l.safe.fits, by rw [h.values]; exact l.safe.out,
      by rw [h.values]; exact l.safe.apart⟩, by rw [h.sp]; exact l.stack,
    by rw [h.sp]; exact l.code, by rw [h.sp,h.values]; exact l.sep,
    by rw [h.basis]; exact keep _ l.basis, by rw [h.slices]; exact keep _ l.slices,
    h.poly.trans l.poly⟩

theorem read (h : Stable base s t) {p : W} (i : Input s p) : view t.mem p = view s.mem p := by
  apply view_frame i.fits
  intro a ha
  have ns := i.stack
  have nv := i.values
  unfold Apart at *
  apply h.frame <;> unfold Within at * <;> omega

end Stable
end Hinoki
