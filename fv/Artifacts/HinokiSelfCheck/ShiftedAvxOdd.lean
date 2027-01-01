import Artifacts.HinokiSelfCheck.ShiftedAvxSmall

/-! The final comparison uses the element count in RCX. Only the odd
path converts this count to bytes and writes another element. -/
namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Single Spec.F128 Kernels.BinaryField.ShiftedScalar

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

structure OddLayout (I : Image) : Prop where
  test : Scan.Decodes I 499 3 (regs Odd.cmp)
  jump : Scan.Decodes I 502 2 (Threshold.jump false 75)
  bytes : Scan.Decodes I 504 4 (regs Odd.scale [Loc.of])
  input : Scan.Decodes I 508 5 (Odd.fetch 0 16 16 2 1)
  low : Scan.Decodes I 513 6 (product 3 2 0 1 0)
  high : Scan.Decodes I 519 6 (product 1 2 1 1 1)
  xor : Scan.Decodes I 525 4 (mix 1 1 3)
  low2 : Scan.Decodes I 529 6 (product 3 2 0 0 0)
  high2 : Scan.Decodes I 535 6 (product 0 2 1 0 1)
  xor2 : Scan.Decodes I 541 4 (mix 0 0 3)
  imm : Scan.Decodes I 545 5 constant
  poly : Scan.Decodes I 550 5 (vec 2 (.reg 0) (.c 0))
  fold : Scan.Decodes I 555 6 (product 2 0 1 2 0)
  shift : Scan.Decodes I 561 5 (vec 0 zeros (shifted 0))
  addShift : Scan.Decodes I 566 4 (mix 0 1 0)
  finish : Scan.Decodes I 570 4 (mix 0 0 2)
  write : Scan.Decodes I 574 5 Odd.output

theorem oddLayout : OddLayout avx2 := by
  constructor <;> decide +kernel

def compareEvents (b : W) := [quiet (b+499),quiet (b+502)]

private theorem checkOdd {b : W} {s : State} (hm : avx2.In b s.mem)
    (pc : s.rip = b+499) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 2 u s = some (t,compareEvents b) ∧
      t.rip = (if (s.reg 1).toNat < (s.reg 6).toNat then b+504 else b+579) ∧
      t.mem = s.mem ∧ ∀ l : Loc, l ∉ [Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg l = s.reg l := by
  let v := update s (b+502) (u 0) Odd.cmp []
  let t := {v with rip := if Threshold.condition false (s.reg 1) (s.reg 6) = 0
                            then b+504 else (b+504)+75}
  have one : Scan.step bmi (u 0) s = some (v,[quiet (b+499)]) := by
    rw [← pc]
    exact Scan.atOffset bmi layout.x oddLayout.test hm pc rfl
  have two : Scan.step bmi (u 1) v = some (t,[quiet (b+502)]) :=
    Scan.atOffset bmi layout.x oddLayout.jump (base := b) hm rfl rfl
  refine ⟨t,?_,?_,rfl,?_⟩
  · rw [Scan.run,one]
    simp only [bind,Option.bind,Scan.run,two,pure]
    rfl
  · simp only [t,Threshold.ae,BitVec.add_assoc]; rfl
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    obtain ⟨cf,ofl,zf,sf⟩ := hl
    simp only [t,v,update,Odd.cmp,X86.subFlags,X86.zs,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,setAll,cf,ofl,zf,sf,ite_false]

def oddWork (b src : W) :=
  [⟨b+508,src,16,false,[]⟩, quiet (b+513), quiet (b+519), quiet (b+525),
   quiet (b+529), quiet (b+535), quiet (b+541), quiet (b+545), quiet (b+550),
   quiet (b+555), quiet (b+561), quiet (b+566), quiet (b+570)]

private theorem calculateOdd {b c d : W} {s : State} (hm : avx2.In b s.mem)
    (pc : s.rip = b+508) (src : (Odd.address s 7).toNat % 16 = 0)
    (lo : s.reg (.v 1 0) = c) (sl : s.reg (.v 1 1) = c0 d)
    (hi : s.reg (.v 0 0) = d) (sh : s.reg (.v 0 1) = c1 c d)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (oddWork b (Odd.address s 7)) (fun t =>
      t.rip = b+574 ∧ t.mem = s.mem ∧ Kept s t ∧
      result t = mul (loadElement s.mem (Odd.address s 7)) (d ++ c)) := by
  have h := oddLayout
  let a i := s.mem.word (Odd.address s 7) 16 i
  let v := put s (b+513) 2 (a 0) (a 1)
  have one : Scan.step bmi (u 0) s = some (v,[⟨b+508,Odd.address s 7,16,false,[]⟩]) := by
    have addr : s.reg 1 + (s.reg 7 + (0 : W)) = Odd.address s 7 := by
      rw [show s.reg 7 + 0 = s.reg 7 from BitVec.add_zero _, BitVec.add_comm]; rfl
    refine Scan.atOffset bmi layout.x h.input hm pc ?_
    simp only [Odd.fetch,Odd.addr,Micro.step,E.add,E.op2,E.c,E.reg,E.eval,Src.eval,
      Op.eval,pc,addr,src]
    rfl
  unfold oddWork
  refine Single.next one ?_
  refine vector (b := b) layout.x h.low hm rfl ?_
  refine vector (b := b) layout.x h.high hm rfl ?_
  refine vector (b := b) layout.x h.xor hm rfl ?_
  refine vector (b := b) layout.x h.low2 hm rfl ?_
  refine vector (b := b) layout.x h.high2 hm rfl ?_
  refine vector (b := b) layout.x h.xor2 hm rfl ?_
  refine immediate (b := b) h.imm hm rfl ?_
  refine vector (b := b) layout.x h.poly hm rfl ?_
  refine vector (b := b) layout.x h.fold hm rfl ?_
  refine vector (b := b) layout.x h.shift hm rfl ?_
  dsimp only
  rw [zero_eq, shift_eq]
  refine vector (b := b) layout.x h.addShift hm rfl ?_
  refine vector (b := b) layout.x h.finish hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,?_⟩
  · intro r ne hr
    simp (disch := decide) only [keeps _ hr]
    simp only [setResidue,ne,ite_false]
    simp (disch := decide) only [v,keeps _ hr]
  · change raw (a 0) (a 1) (s.reg (.v 1 0)) (s.reg (.v 1 1))
      (s.reg (.v 0 0)) (s.reg (.v 0 1)) 0x87 = _
    rw [lo,sl,hi,sh,raw_eq]
    rfl
def oddBodyEvents (b src dst : W) :=
  ([quiet (b+504)] ++ oddWork b src) ++ [⟨b+574,dst,16,true,[]⟩]

private theorem multiplyOdd {b c d : W} {s : State} (hm : avx2.In b s.mem) (pc : s.rip = b+504)
    (lo : s.reg (.v 1 0) = c) (sl : s.reg (.v 1 1) = c0 d)
    (hi : s.reg (.v 0 0) = d) (sh : s.reg (.v 0 1) = c1 c d)
    (src : (Pcl.ptr (s.reg 7) (s.reg 1).toNat).toNat % 16 = 0)
    (dst : (Pcl.ptr (s.reg 2) (s.reg 1).toNat).toNat % 16 = 0)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 15 u s = some (t,oddBodyEvents b (Pcl.ptr (s.reg 7) (s.reg 1).toNat)
      (Pcl.ptr (s.reg 2) (s.reg 1).toNat)) ∧ t.rip = b+579 ∧
      t.mem = storeElement s.mem (Pcl.ptr (s.reg 2) (s.reg 1).toNat)
        (mul (loadElement s.mem (Pcl.ptr (s.reg 7) (s.reg 1).toNat)) (d ++ c)) ∧
      ∀ r : Loc, Wide.Protected r → t.reg r = s.reg r := by
  let v := update s (b+508) (u 0) Odd.scale [Loc.of]
  have one : Scan.step bmi (u 0) s = some (v,[quiet (b+504)]) := by
    rw [← pc]
    exact Scan.atOffset bmi layout.x oddLayout.bytes hm pc rfl
  have beginRun : Scan.run bmi 1 u s = some (v,[quiet (b+504)]) := by
    rw [Scan.run,one]; rfl
  have idx : v.reg 1 = Pcl.offset (s.reg 1).toNat := by
    change s.reg 1 <<< (4 : Nat) = _
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Pcl.offset,
      BitVec.toNat_ofNat,Nat.mul_comm]
  have input : Odd.address v 7 = Pcl.ptr (s.reg 7) (s.reg 1).toNat := by
    rw [Odd.address,idx]; rfl
  obtain ⟨w,run,q,mem,keep,val⟩ := calculateOdd (s := v) hm rfl
    (by rw [input]; exact src) lo sl hi sh bmi (fun i => u (i+1))
  rw [input] at run val
  let dest := Pcl.ptr (s.reg 2) (s.reg 1).toNat
  let z : State := ⟨w.reg,storeElement w.mem dest (result w),b+579⟩
  have ptr : w.reg 1 + (w.reg 2 + 0) = dest := by
    erw [keep 1 (by decide) (by decide),keep 2 (by decide) (by decide),idx,
      BitVec.add_zero,BitVec.add_comm]; rfl
  have last : Scan.step bmi (u 14) w = some (z,[⟨b+574,dest,16,true,[]⟩]) := by
    refine Scan.atOffset bmi layout.x oddLayout.write (by rw [mem]; exact hm) q ?_
    have ok : dest.toNat % 16 = 0 := dst
    simp only [Odd.output,Odd.addr,Micro.step,E.add,E.op2,E.c,E.reg,E.eval,Src.eval,
      Op.eval,q,ptr,ok,z,storeElement,result,BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left]
    rfl
  have endRun : Scan.run bmi 1 (fun i => u (i+14)) w = some (z,[⟨b+574,dest,16,true,[]⟩]) :=
    by rw [Scan.run,last]; rfl
  refine ⟨z,Scan.append (Scan.append beginRun run) endRun,rfl,?_,?_⟩
  · change storeElement w.mem dest (result w) = _
    rw [mem,val]; rfl
  · intro r hr
    obtain ⟨safe,bound⟩ := preserved hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    obtain ⟨h0,h1,cf,ofl,zf,sf⟩ := safe
    change w.reg r = _
    rw [keep r h0 (.inl bound)]
    simp only [v,update,Odd.scale,X86.zs,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,setAll,h1,cf,ofl,zf,sf,ite_false]

def oddEvents (b src dst : W) (n : Nat) :=
  if Wide.done n < n then
    compareEvents b ++ oddBodyEvents b (Pcl.ptr src (Wide.done n)) (Pcl.ptr dst (Wide.done n))
  else compareEvents b

theorem odd {s t : State} {b : W} (room : Pcl.Room avx2 b (s.reg 7) (s.reg 2) (s.reg 6).toNat)
    (hm : avx2.In b t.mem) (pc : t.rip = b+499)
    (index : t.reg 1 = BitVec.ofNat 64 (Wide.done (s.reg 6).toNat))
    (written : Wide.Prefix s (Wide.done (s.reg 6).toNat) t.mem)
    (fixed : Wide.Fixed s t) (scalar : Ready t (s.reg 8) (s.reg 9)) (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi (oddEvents b (s.reg 7) (s.reg 2) (s.reg 6).toNat).length u t =
      some (v,oddEvents b (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧
      v.rip = b+579 ∧ Wide.Prefix s (s.reg 6).toNat v.mem ∧ Wide.Fixed s v := by
  obtain ⟨v,run,q,m,k⟩ := checkOdd hm pc bmi u
  have idx : (t.reg 1).toNat = Wide.done (s.reg 6).toNat := by
    rw [index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt written.le (s.reg 6).isLt)]
  have keep : Wide.Fixed s v := by
    intro r hr
    refine (k r ?_).trans (fixed r hr)
    exact fun h => (preserved hr).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  rw [idx,fixed 6 (by decide)] at q
  unfold oddEvents
  split <;> rename_i h
  · rw [ite_eq_left h] at q
    have ix : (v.reg 1).toNat = Wide.done (s.reg 6).toNat := by rw [k 1 (by decide),idx]
    obtain ⟨z,tail,p,mem,kept⟩ := multiplyOdd (by rw [m]; exact hm) q
      ((k _ (by decide)).trans scalar.lo) ((k _ (by decide)).trans scalar.shiftedLo)
      ((k _ (by decide)).trans scalar.hi) ((k _ (by decide)).trans scalar.shiftedHi)
      (by rw [keep 7 (by decide),ix]; exact room.input.align h)
      (by rw [keep 2 (by decide),ix]; exact room.output.align h)
      bmi (fun i => u (i+2))
    rw [keep 7 (by decide),keep 2 (by decide),ix] at tail mem
    refine ⟨z,Scan.append (n := 2) (k := 15) run tail,p,?_,
      fun r hr => (kept r hr).trans (keep r hr)⟩
    rw [mem,m]
    exact lastStore room written (by unfold Wide.done at h ⊢; omega)
  · rw [ite_eq_right h] at q
    have e : Wide.done (s.reg 6).toNat = (s.reg 6).toNat := Nat.le_antisymm written.le (Nat.le_of_not_gt h)
    rw [e] at written
    exact ⟨v,run,q,by rw [m]; exact written,keep⟩

end Artifacts.HinokiSelfCheck.ShiftedAvx
