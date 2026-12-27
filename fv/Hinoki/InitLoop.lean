import Hinoki.RowEntry
import Hinoki.InitProduct
import Hinoki.InitTail
import Hinoki.InitNext

/-! Invariant of the 128-element initialization loop. No assumptions
about initial contents of the output are needed. Each iteration writes
one new element and preserves every earlier one. -/
namespace Hinoki.BuildRow
open Isa Isa.Core Machine Caller AccumulateShifted

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def initial (s : State) :=
  Spec.TracePacking.initial (view s.mem (s.reg 15)) (InitSetup.mask s)
    (InitSetup.hi s ++ InitSetup.lo s)

def Frame (s t : State) := ∀ x, ¬ Within x (values s) 2048 → t.mem x = s.mem x

structure Invariant (base : W) (s t : State) (n : Nat) : Prop where
  pc : t.rip = InitNext.atIndex (ReducePrefix.entry base) n
  ax : t.reg 0 = 0
  idx : t.reg 1 = BitVec.ofNat 64 n
  dual : t.reg 2 = basis base
  sp : t.reg 4 = s.reg 4
  claim : t.reg 5 = s.reg 5
  lower : t.reg 6 = InitSetup.lo s
  upper : t.reg 7 = InitSetup.hi s
  one : t.reg 8 = 1
  scaled : t.reg 9 = BitVec.ofNat 64 (16*n)
  slices : t.reg 14 = s.reg 14
  seeds : t.reg 15 = s.reg 15
  poly : t.reg (.v 2 0) = 0x87
  dot : InitProduct.dot t = InitSetup.mask s
  mixed : t.reg (.v 1 0) = t.reg (.v 0 1) ^^^ t.reg (.v 0 0)
  frame : Frame s t
  done : ∀ i : Fin 128, i.val < n → weight t.mem (values s) i = initial s i

variable {base target : W} {scratch : Nat} {s t : State}

theorem start (h : InitSetup.Post base s t) : Invariant base s t 0 :=
  ⟨h.pc, h.ax, h.idx, h.dual, h.sp, h.claim, h.lower, h.upper, h.one, h.scaled,
    h.slices, h.seeds, h.poly, h.dot, h.mixed, fun _ _ => by rw [h.mem],
    fun _ impossible => by omega⟩

theorem Valid.outFit (h : Valid base target scratch s) : (values s).toNat + 2048 ≤ 2^64 := by
  have := h.locals
  rw [values, BitVec.toNat_add, show (0x120 : W).toNat = 0x120 by rfl]
  omega

theorem Valid.basisAddr (h : Valid base target scratch s) :
    (basis base).toNat = base.toNat - 0x26eca0 := by
  have := h.lower
  rw [basis, BitVec.toNat_sub, show (0x26eca0 : W).toNat = 0x26eca0 by rfl]
  omega

theorem Valid.tableFit (h : Valid base target scratch s) :
    (basis base).toNat + 2064 ≤ 2^64 := by
  rw [h.basisAddr]; omega

theorem Valid.preFit (h : Valid base target scratch s) :
    (ReducePrefix.entry base).toNat + 418 ≤ 2^64 := by
  have := h.upper
  rw [ReducePrefix.entry, BitVec.toNat_add, show (0x180 : W).toNat = 0x180 by rfl]
  omega

theorem Valid.preSep (h : Valid base target scratch s) :
    Apart (ReducePrefix.entry base) 418 (values s) 2048 := by
  have := h.upper
  have dis := h.codeOut
  unfold Apart at *
  rw [ReducePrefix.entry, BitVec.toNat_add, show (0x180 : W).toNat = 0x180 by rfl]
  omega

theorem Frame.code {I : Image} {b : W} (f : Frame s t)
    (hm : I.In b s.mem) (bound : b.toNat + I.bytes.length ≤ 2^64)
    (sep : Apart b I.bytes.length (values s) 2048) : I.In b t.mem := by
  intro k v hv
  have hk := (List.getElem?_eq_some_iff.mp hv).1
  refine (f _ ?_).trans (hm k v hv)
  unfold Apart at sep
  rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Valid.codeHere (h : Valid base target scratch s) (f : Frame s t) :
    ReducePrefix.image.In (ReducePrefix.entry base) t.mem :=
  f.code h.code h.preFit h.preSep

theorem Frame.row {p : W} {n : Nat} (f : Frame s t) (fits : p.toNat + 2048 ≤ 2^64)
    (size : 2048 ≤ n) (sep : Apart p n (values s) 2048) :
    view t.mem p = view s.mem p := by
  apply view_frame fits
  intro x hx
  apply f
  unfold Apart at sep
  unfold Within at *
  omega

private theorem other {m m' : Mem} {p : W} {i j : Fin 128}
    (fits : p.toNat + 2048 ≤ 2^64) (ne : j.val < i.val)
    (same : ∀ x, ¬ Within x (address p i) 16 → m' x = m x) :
    weight m' p j = weight m p j := by
  have eq (k : Nat) : m'.word (address p j) 16 k = m.word (address p j) 16 k := by
    apply Abi.word_congr
    intro l _ hl
    apply same
    rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, address_nat fits, address_nat fits]
    omega
  rw [weight, weight, eq, eq]

def lane (b : W) (s : State) (i : Fin 128) :=
  let p := ReducePrefix.entry b
  InitProduct.events p (address (s.reg 15) i) (address (basis b) i) ++
    InitTail.events p s i ++ InitNext.events p

private theorem step (bmi1 : Bool) (h : Valid base target scratch s)
    (u : Choices) (i : Fin 128) (v : Invariant base s t i.val) :
    Scan.Runs bmi1 t u (lane base s i) (fun w => Invariant base s w (i.val+1)) := by
  let b := ReducePrefix.entry base
  have code := h.codeHere v.frame
  have seed : InitProduct.seedPtr t = address (s.reg 15) i := by
    rw [InitProduct.seedPtr, v.seeds, v.scaled]; rfl
  have dual : InitProduct.dualPtr t = address (basis base) i := by
    rw [InitProduct.dualPtr, v.dual, v.scaled]; rfl
  have fit : (basis base).toNat + 2048 ≤ 2^64 := by have := h.tableFit; omega
  have aligned : (basis base).toNat % 16 = 0 := by
    have := h.aligned
    rw [h.basisAddr]; omega
  obtain ⟨p, rp, pp⟩ := InitProduct.correct bmi1 t u b code
    (by rw [v.pc, InitNext.atIndex, ite_eq_right (by omega)])
    (by rw [seed, address_nat h.seeds]; have := h.seedAlign; omega)
    (by rw [dual, address_nat fit]; omega) v.poly v.mixed
  rw [seed, dual] at rp
  have reg (r : Loc) (hr : r < Loc.v 3 0) := pp.frame r (.inl hr)
  have sp := (reg 4 (by decide)).trans v.sp
  have dst : InitTail.values p = values s := by rw [InitTail.values, sp]; rfl
  have src := (reg 15 (by decide)).trans v.seeds
  obtain ⟨q,rq,qp⟩ := InitTail.correct bmi1 p (fun j => u (j+26)) b i
    (by rw [pp.mem]; exact code) pp.pc ((reg 0 (by decide)).trans v.ax)
    ((reg 8 (by decide)).trans v.one) ((reg 1 (by decide)).trans v.idx)
    ((reg 9 (by decide)).trans v.scaled) h.preFit (by rw [dst]; exact h.outFit)
    (by rw [dst]; exact h.preSep)
  have single : ∀ x, ¬ Within x (address (values s) i) 16 → q.mem x = t.mem x := by
    intro x hx
    rw [qp.frame x (by rw [dst]; exact hx),pp.mem]
  have frame : Frame s q := by
    intro x hx
    refine (single x ?_).trans (v.frame x hx)
    rw [Within,address_nat h.outFit]; unfold Within at hx; omega
  have val : weight q.mem (values s) i = initial s i := by
    have sv := v.frame.row h.seeds (by decide) h.seedsOut
    have dv := (v.frame.row fit (by decide) h.tableOut).trans
      (Basis.view_eq (Basis.mapped_iff.mp h.table))
    have curr := qp.stored
    rw [dst, pp.product, pp.mem, reg 7 (by decide), reg 6 (by decide), src, seed, dual,
        v.dot, v.upper, v.lower] at curr
    change weight q.mem (values s) i =
      Spec.F128.add (Spec.F128.mul (view t.mem (s.reg 15) i) (view t.mem (s.reg 15) i))
        (Spec.F128.mul (view t.mem (basis base) i) (InitSetup.mask s)) ^^^
      TargetBit.select (InitSetup.hi s) (InitSetup.lo s) i ^^^ view t.mem (s.reg 15) i at curr
    rw [curr,sv,dv,TargetBit.correct,initial,Spec.TracePacking.initial]
    unfold Spec.F128.add
    ac_rfl
  have keep (r : Loc) (ok : r ∉ [3,10,11,12,13,Loc.cf,Loc.zf,Loc.sf,Loc.of])
      (small : r < Loc.v 3 0) : q.reg r = t.reg r := by
    refine (qp.regs r ?_ small).trans (reg r small)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok ⊢
    grind
  obtain ⟨w,rw',wp⟩ := InitNext.correct bmi1 q
    (fun j => u (j+(26+(InitTail.events b p i).length))) b i (h.codeHere frame) qp.pc
    ((keep 1 (by decide) (by decide)).trans v.idx)
    ((keep 9 (by decide) (by decide)).trans v.scaled)
  have done : ∀ j : Fin 128, j.val < i.val+1 → weight w.mem (values s) j = initial s j := by
    intro j hj
    rw [wp.mem]
    by_cases e : j = i
    · subst j; exact val
    · rw [other h.outFit (show j.val < i.val by omega) single, v.done j (by omega)]
  have eq : InitTail.events b p i = InitTail.events b s i := by
    unfold InitTail.events InitTail.values
    rw [sp,src]
  have run := Scan.append (Scan.append rp rq) rw'
  rw [eq] at run
  refine ⟨w, ?_, wp.pc, ?_, wp.idx, ?_, ?_, ?_, ?_, ?_, ?_, wp.scaled,
    ?_, ?_, ?_, ?_, ?_, by intro x hx; rw [wp.mem]; exact frame x hx, done⟩
  · exact run
  all_goals have dot := v.dot
  all_goals unfold InitProduct.dot at dot
  all_goals try unfold InitProduct.dot
  all_goals
    simp (disch := decide) only [wp.kept, keep, v.ax, v.dual, v.sp, v.claim, v.lower,
      v.upper, v.one, v.slices, v.seeds, v.poly, dot, v.mixed]

/-- Exact trace up through the first n lanes. The loop never reads the
previous contents of the output, including when n = 0. -/
def lanes (base : W) (s : State) : Nat → List Event
  | 0 => []
  | n+1 => lanes base s n ++ if h : n < 128 then lane base s ⟨n,h⟩ else []

theorem lane_count (base : W) (s : State) (n : Nat) (le : n ≤ 128) :
    (lanes base s n).length = n * 51 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lanes, dite_eq_left (show n < 128 by omega), List.length_append, ih (by omega),
      Nat.succ_mul]
    rfl

def events (base : W) (s : State) (n : Nat) :=
  InitSetup.events (ReducePrefix.entry base) s ++ lanes base s n

theorem initializeRow (bmi1 : Bool) (h : Valid base target scratch s) (u : Choices)
    (n : Nat) (le : n ≤ 128) :
    ∃ t, Scan.run bmi1 (14+n*51) u s = some (t,events base s n) ∧ Invariant base s t n := by
  induction n with
  | zero =>
    obtain ⟨t,run,p⟩ := InitSetup.correct bmi1 s u base h.code h.pc
    refine ⟨t, ?_, start p⟩
    rw [events, lanes, List.append_nil]
    exact run
  | succ n ih =>
    obtain ⟨t,run,v⟩ := ih (by omega)
    let i : Fin 128 := ⟨n, by omega⟩
    obtain ⟨w,follow,next⟩ := step bmi1 h (fun j => u (j+(14+n*51))) i v
    refine ⟨w, ?_, next⟩
    have len : (lane base s i).length = 51 := rfl
    rw [len] at follow
    rw [Nat.succ_mul, ← Nat.add_assoc, events, lanes,
      dite_eq_left (show n < 128 by omega), ← List.append_assoc]
    exact Scan.append run follow

end Hinoki.BuildRow
