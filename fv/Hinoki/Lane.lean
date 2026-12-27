import Hinoki.Layout
import Hinoki.Contribution
import Hinoki.InspectScan

namespace Hinoki.Lane
open Isa Isa.Core Machine Spec.TracePacking

def events (base sp out dual : W) (i : Index) (mask : Spec.F128.Element) :=
  let p := address sp i
  if mask = 0 then Iteration.zeroEvents base p else
    Iteration.events base p ++ (Product.events base (address dual i) ++
      (ProductExit.events base ++ (Coordinates.trace base out mask ++ Advance.events base p)))

structure Post (base : W) (s t : State) (i : Index) : Prop where
  stable : Stable base s t
  pc : t.rip = Advance.exitPC base i
  index : t.reg 2 = BitVec.ofNat 64 (i.val+1)
  outer : t.reg 0 = s.reg 0
  slice : Product.slice t = Product.slice s
  cross : t.reg (.v 2 0) = t.reg (.v 1 1) ^^^ t.reg (.v 1 0)
  result : buffers t = update (view s.mem (s.reg 1)) (Product.slice s) i (buffers s)

private theorem post {s t : State} {base : W} {i : Index}
    (l : Layout base s) (pc : t.rip = Advance.exitPC base i)
    (idx : t.reg 2 = BitVec.ofNat 64 (i.val+1))
    (regs : ∀ r : Loc, r ∉ [2,6,7,8,9,10,11,12,13,15,Loc.cf,Loc.zf,Loc.sf,Loc.of] →
      (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r)
    (mapped : Kernel.image.In base t.mem)
    (frame : ∀ a, ¬ Within a (s.reg 14) 2048 → ¬ Within a (address (s.reg 4) i) 16 →
      t.mem a = s.mem a)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0))
    (row : ∀ j, weight t.mem (s.reg 4) j = if j = i then Spec.F128.mulByX (weight s.mem (s.reg 4) i)
      else weight s.mem (s.reg 4) j)
    (output : ∀ j : Index, weight t.mem (s.reg 14) j =
      if (weight s.mem (s.reg 4) i).getLsbD j.val then
        Spec.F128.add (weight s.mem (s.reg 14) j)
          (Spec.F128.mul (weight s.mem (s.reg 1) i) (Product.slice s))
      else weight s.mem (s.reg 14) j) : Post base s t i := by
  have sp := regs 4 (by decide) (by decide)
  have out := regs 14 (by decide) (by decide)
  have lo := regs (.v 1 0) (by decide) (by decide)
  have hi := regs (.v 1 1) (by decide) (by decide)
  refine ⟨⟨sp, out, regs 1 (by decide) (by decide), regs 3 (by decide) (by decide),
    regs (.v 0 0) (by decide) (by decide), regs 5 (by decide) (by decide),
    regs .mxcsr (by decide) (by decide), mapped, ?_⟩, pc, idx, regs 0 (by decide) (by decide),
    ?_, ?_, ?_⟩
  · intro a ns nv
    have off := address_nat l.stack i
    apply frame a nv
    unfold Within at *
    omega
  · rw [Product.slice, lo, hi]; rfl
  · rw [lo, hi, regs (.v 2 0) (by decide) (by decide), cross]
  · rw [buffers, sp, out]
    simp only [Spec.TracePacking.update, buffers, view, funext row, funext output]
    rfl

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Index)
    (l : Layout base s) (pc : s.rip = base+0x9e) (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    Scan.Runs bmi1 s u (events base (s.reg 4) (s.reg 14) (s.reg 1) i ((buffers s).weights i))
      (Post base s · i) := by
  change Scan.Runs _ _ _ (events _ _ _ _ _ (weight s.mem (s.reg 4) i)) _
  by_cases z : weight s.mem (s.reg 4) i = 0
  · obtain ⟨t, run, p⟩ := InspectScan.zero bmi1 s u base i l.safe.code pc l.safe.fits l.stack l.code idx z
    simp only [events, ite_eq_left z]
    refine ⟨t, run, post l p.pc p.index ?_ p.mapped (fun a _ => p.frame a) cross p.row ?_⟩
    · intro r hr _
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a,b,c,d,e,_,_,_,_,_,cf,zf,sf,ofl⟩ := hr
      exact p.registers r (by simp [a,b,c,d,e,cf,zf,sf,ofl])
    · have unchanged : view t.mem (s.reg 14) = view s.mem (s.reg 14) := by
        apply view_frame l.safe.out
        intro a h
        apply p.frame
        have off := address_nat l.stack i
        have sep := l.sep
        unfold Apart at sep
        unfold Within at *
        omega
      intro j
      rw [z]
      simpa [view] using congrFun unchanged j
  obtain ⟨v, read, a⟩ := InspectScan.inspect bmi1 s u base i l.safe.code pc idx
  have sp := a.frame 4 (by decide)
  have out := a.frame 14 (by decide)
  have ptr : ProductStart.pointer v = address (s.reg 1) i := by
    rw [ProductStart.pointer, a.scaled, a.frame 1 (by decide), BitVec.add_comm]; rfl
  have loaded : v.reg 6 ++ v.reg 7 = weight s.mem (s.reg 4) i := by rw [a.loaded, a.mem, sp]
  have dual : Product.dual v = weight s.mem (s.reg 1) i := by
    rw [Product.dual, ProductStart.hi, ProductStart.lo, ptr, a.mem]; rfl
  have slice : Product.slice v = Product.slice s := by
    rw [Product.slice, a.frame (.v 1 0) (by decide), a.frame (.v 1 1) (by decide)]; rfl
  have safe : Coordinates.Safe base v :=
    ⟨by rw [a.mem]; exact l.safe.code, l.safe.fits, by rw [out]; exact l.safe.out,
     by rw [out]; exact l.safe.apart⟩
  obtain ⟨t, run, p⟩ := Contribution.correct bmi1 v (fun j => u (j+7)) base i safe
    (by rw [a.pc, Branch.exitPC, ite_eq_right z])
    (by rw [sp]; exact l.stack) (by rw [sp]; exact l.code)
    (by rw [sp,out]; exact l.sep) ((a.frame 2 (by decide)).trans idx) a.scaled a.loaded
    (by rw [a.mem,sp]; exact z)
    (by rw [ptr, address_nat l.basis.fits]; have := l.basis.aligned; omega)
    ((a.frame (.v 0 0) (by decide)).trans l.poly)
    (by rw [a.frame (.v 2 0) (by decide), a.frame (.v 1 1) (by decide),
      a.frame (.v 1 0) (by decide), cross])
  unfold Contribution.events FromProduct.events at run
  rw [ptr, out, loaded, sp] at run
  simp only [events, ite_eq_right z]
  refine ⟨t, ?_, post l p.pc p.index ?_ p.mapped ?_ cross ?_ ?_⟩
  · rw [List.length_append]; exact Scan.append read run
  · intro r hr vec
    refine (p.regs r hr vec).trans (a.frame r ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨_,b,c,d,e,_,_,_,_,_,cf,zf,sf,ofl⟩ := hr
    simp [b,c,d,e,cf,zf,sf,ofl]
  · simpa only [out,sp,a.mem] using p.frame
  · simpa only [sp,a.mem] using p.row
  · simpa only [out,sp,a.mem,dual,slice] using p.output

end Hinoki.Lane
