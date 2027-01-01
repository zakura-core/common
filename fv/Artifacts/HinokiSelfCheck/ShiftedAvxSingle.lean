import Artifacts.HinokiSelfCheck.ShiftedAvxMath
import Kernels.BinaryField.X86.Odd

/-! The inline product for length one uses two different halves of
VPBLENDD to assemble the high limbs of the scalar and shifted scalar. -/
namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Single Spec.F128 Kernels.BinaryField.ShiftedScalar

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

structure SingleLayout (I : Image) : Prop where
  lo : Scan.Decodes I 107 5 (vec 0 (.reg 8) (.c 0))
  dup : Scan.Decodes I 112 5 (vec 0 (.reg (.v 0 0)) (.reg (.v 0 0)))
  hi : Scan.Decodes I 117 5 (vec 1 (.reg 9) (.c 0))
  pack : Scan.Decodes I 122 4 (vec 2 (.reg (.v 0 0)) (.reg (.v 1 0)))
  imm : Scan.Decodes I 126 5 constant
  poly : Scan.Decodes I 131 5 (vec 3 (.reg 0) (.c 0))
  cross : Scan.Decodes I 136 6 (product 2 2 1 3 0)
  add : Scan.Decodes I 142 4 (mix 4 2 0)
  blend : Scan.Decodes I 146 6 (vec 1 (Wide.high 1 0) (Wide.high 4 1))
  unpack : Scan.Decodes I 152 4 (vec 0 (.reg (.v 0 0)) (.reg (.v 2 0)))
  read : Scan.Decodes I 156 4 (load 0 16 16 2 1)
  low : Scan.Decodes I 160 6 (product 4 2 0 0 0)
  high : Scan.Decodes I 166 6 (product 0 2 1 0 1)
  xor : Scan.Decodes I 172 4 (mix 0 0 4)
  low2 : Scan.Decodes I 176 6 (product 4 2 0 1 0)
  high2 : Scan.Decodes I 182 6 (product 1 2 1 1 1)
  xor2 : Scan.Decodes I 188 4 (mix 1 1 4)
  fold : Scan.Decodes I 192 6 (product 2 1 1 3 0)
  shift : Scan.Decodes I 198 5 (vec 1 zeros (shifted 1))
  addShift : Scan.Decodes I 203 4 (mix 0 0 1)
  finish : Scan.Decodes I 207 4 (mix 0 0 2)
  write : Scan.Decodes I 211 4 Single.store

theorem singleLayout : SingleLayout avx2 := by
  constructor <;> decide +kernel

private theorem high_eq (s : State) (nx : W) (d i : Nat) :
    Single.eval s nx (Wide.high d i) = s.reg (.v d i) :=
  Single.shuffle_eq {s with reg := fun _ => s.reg (.v d i)} nx 0

def setResidue (s : State) (nx : W) : State :=
  ⟨fun r => if r = 0 then 0x87 else s.reg r, s.mem, nx⟩

theorem immediate {b : W} {s : State} {n : Nat} {bmi : Bool} {u : Choices}
    {es : List Event} {P : State → Prop}
    (inst : Scan.Decodes avx2 n 5 constant) (hm : avx2.In b s.mem)
    (pc : s.rip = b + BitVec.ofNat 64 n)
    (rest : Scan.Runs bmi (setResidue s (b+BitVec.ofNat 64 (n+5))) (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b+BitVec.ofNat 64 n) :: es) P := by
  refine Single.next ?_ rest
  rw [← pc]
  exact Scan.atOffset bmi layout.x inst hm pc rfl

def singleInit (b : W) :=
  [quiet (b+107), quiet (b+112), quiet (b+117), quiet (b+122), quiet (b+126),
   quiet (b+131), quiet (b+136), quiet (b+142), quiet (b+146), quiet (b+152)]

private theorem prepareSingle {b : W} {s : State} (hm : avx2.In b s.mem)
    (pc : s.rip = b+107) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (singleInit b) (fun t =>
      t.rip = b+156 ∧ t.mem = s.mem ∧ Kept s t ∧
      t.reg (.v 0 0) = s.reg 8 ∧ t.reg (.v 0 1) = c0 (s.reg 9) ∧
      t.reg (.v 1 0) = s.reg 9 ∧ t.reg (.v 1 1) = c1 (s.reg 8) (s.reg 9) ∧
      t.reg (.v 3 0) = 0x87) := by
  have h := singleLayout
  unfold singleInit
  refine vector layout.x h.lo hm pc ?_
  refine vector (b := b) layout.x h.dup hm rfl ?_
  refine vector (b := b) layout.x h.hi hm rfl ?_
  refine vector (b := b) layout.x h.pack hm rfl ?_
  refine immediate (b := b) h.imm hm rfl ?_
  refine vector (b := b) layout.x h.poly hm rfl ?_
  refine vector (b := b) layout.x h.cross hm rfl ?_
  refine vector (b := b) layout.x h.add hm rfl ?_
  refine vector (b := b) layout.x h.blend hm rfl ?_
  dsimp only
  simp only [high_eq]
  refine vector (b := b) layout.x h.unpack hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,rfl⟩
  · intro r ne hr
    simp (disch := decide) only [keeps _ hr]
    simp only [setResidue,ne,ite_false]
    simp (disch := decide) only [keeps _ hr]
  · exact BitVec.xor_comm _ _

def singleWork (b src : W) :=
  [⟨b+156,src,16,false,[]⟩, quiet (b+160), quiet (b+166), quiet (b+172),
   quiet (b+176), quiet (b+182), quiet (b+188), quiet (b+192), quiet (b+198),
   quiet (b+203), quiet (b+207)]

private theorem calculateSingle {b c d : W} {s : State} (hm : avx2.In b s.mem)
    (pc : s.rip = b+156) (aligned : (s.reg 7).toNat % 16 = 0)
    (lo : s.reg (.v 0 0) = c) (sl : s.reg (.v 0 1) = c0 d)
    (hi : s.reg (.v 1 0) = d) (sh : s.reg (.v 1 1) = c1 c d)
    (poly : s.reg (.v 3 0) = 0x87) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (singleWork b (s.reg 7)) (fun t =>
      t.rip = b+211 ∧ t.mem = s.mem ∧ Kept s t ∧
      result t = mul (loadElement s.mem (s.reg 7)) (d ++ c)) := by
  have h := singleLayout
  let a i := s.mem.word (s.reg 7) 16 i
  let v := put s (b+160) 2 (a 0) (a 1)
  have one : Scan.step bmi (u 0) s = some (v,[⟨b+156,s.reg 7,16,false,[]⟩]) := by
    refine Scan.atOffset bmi layout.x h.read hm pc ?_
    have addr : s.reg 7 + (0 : W) = s.reg 7 := BitVec.add_zero _
    simp only [load, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
      Op.eval, pc, addr, aligned]
    rfl
  unfold singleWork
  refine Single.next one ?_
  refine vector (b := b) layout.x h.low hm rfl ?_
  refine vector (b := b) layout.x h.high hm rfl ?_
  refine vector (b := b) layout.x h.xor hm rfl ?_
  refine vector (b := b) layout.x h.low2 hm rfl ?_
  refine vector (b := b) layout.x h.high2 hm rfl ?_
  refine vector (b := b) layout.x h.xor2 hm rfl ?_
  refine vector (b := b) layout.x h.fold hm rfl ?_
  refine vector (b := b) layout.x h.shift hm rfl ?_
  dsimp only
  rw [zero_eq, shift_eq]
  refine vector (b := b) layout.x h.addShift hm rfl ?_
  refine vector (b := b) layout.x h.finish hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,?_⟩
  · intro r _ hr
    simp (disch := decide) only [v,keeps _ hr]
  · change raw (a 0) (a 1) (s.reg (.v 0 0)) (s.reg (.v 0 1))
      (s.reg (.v 1 0)) (s.reg (.v 1 1)) (s.reg (.v 3 0)) = _
    rw [lo,sl,hi,sh,poly,raw_eq]
    rfl

def singleEvents (b src dst : W) :=
  (singleInit b ++ singleWork b src) ++ [⟨b+211,dst,16,true,[]⟩]

theorem single {b : W} {s : State} (hm : avx2.In b s.mem) (pc : s.rip = b+107)
    (src : (s.reg 7).toNat % 16 = 0) (dst : (s.reg 2).toNat % 16 = 0)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 22 u s = some (t,singleEvents b (s.reg 7) (s.reg 2)) ∧
      t.rip = b+215 ∧ t.mem = storeElement s.mem (s.reg 2)
        (mul (loadElement s.mem (s.reg 7)) (s.reg 9 ++ s.reg 8)) ∧ Kept s t := by
  obtain ⟨v,run,p,m,k,lo,sl,hi,sh,poly⟩ := prepareSingle hm pc bmi u
  obtain ⟨w,work,q,m',k',val⟩ := calculateSingle (by rw [m]; exact hm) p
    (by rw [k 7 (by decide) (by decide)]; exact src) lo sl hi sh poly bmi (fun i => u (i+10))
  have kept : Kept s w := fun r ne hr => (k' r ne hr).trans (k r ne hr)
  rw [k 7 (by decide) (by decide)] at val work
  let z : State := ⟨w.reg,storeElement w.mem (s.reg 2) (result w),b+215⟩
  have ptr : w.reg 2 + 0 = s.reg 2 :=
    (BitVec.add_zero _).trans (kept 2 (by decide) (by decide))
  have last : Scan.step bmi (u 21) w = some (z,[⟨b+211,s.reg 2,16,true,[]⟩]) := by
    refine Scan.atOffset bmi layout.x singleLayout.write (by rw [m',m]; exact hm) q ?_
    simp only [Single.store, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
      Op.eval, q, ptr, dst, z, storeElement, result, BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left]
    rfl
  have done : Scan.run bmi 1 (fun i => u (i+21)) w =
      some (z,[⟨b+211,s.reg 2,16,true,[]⟩]) := by rw [Scan.run, last]; rfl
  refine ⟨z,Scan.append (Scan.append run work) done,rfl,?_,kept⟩
  change storeElement w.mem (s.reg 2) (result w) = _
  rw [m',val,m]

end Artifacts.HinokiSelfCheck.ShiftedAvx
