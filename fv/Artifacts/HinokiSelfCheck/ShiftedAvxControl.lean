import Artifacts.HinokiSelfCheck.ShiftedAvxSetup

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Wide (Stay reg regKeep jump)
set_option maxRecDepth 8000

private theorem below (x y : W) : Threshold.condition true x y = 0 ↔ ¬ x.toNat ≤ y.toNat := by
  have sub : x-y = 0 ↔ x.toNat = y.toNat := by
    rw [BitVec.toNat_eq,BitVec.toNat_sub,show (0 : W).toNat = 0 by rfl]
    omega
  simp only [Threshold.condition,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,Nat.add_zero,sub]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,W.ofBool,Nat.ne_of_lt lt,Nat.le_of_lt lt]
  by_cases eq : x.toNat = y.toNat
  · simp [eq,W.ofBool]
  · simp [lt,eq,W.ofBool,show ¬ x.toNat ≤ y.toNat by omega]

variable {s t : State} {b : W} {I : Image} {i : Nat}

private theorem induct (st : Base s t) (p : Wide.Prefix s i t.mem) {v : State}
    (k : Stay t v) (m : v.mem = t.mem) : At s i v :=
  ⟨by rw [m]; exact p,(st.move k).1,(st.move k).2⟩

theorem prepareGroup (h : Layout I) (safe : Safe I b s) (pc : t.rip = b+220)
    (st : Base s t) (written : Wide.Prefix s 0 t.mem) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi t u (prepare b) (fun v => v.rip = b+240 ∧
      v.reg 8 = BitVec.ofNat 64 0 ∧ v.reg 1 = Pcl.offset 2 ∧ At s 0 v) := by
  have hm := mapped written safe
  unfold prepare
  refine reg h.x h.offset hm pc ?_
  refine reg (b := b) h.x h.index hm rfl ?_
  refine reg (b := b) h.x h.nop hm rfl ?_
  refine ⟨_,rfl,rfl,?_,rfl,induct st written ?_ rfl⟩
  · change W.ext (W.ext (t.reg 8) 0 32 ^^^ W.ext (t.reg 8) 0 32) 0 32 = _
    rw [BitVec.xor_self]; rfl
  · intro r hr
    simp (disch := decide) only [regKeep _ hr]

theorem preparePair (h : Layout I) (safe : Safe I b s) (pc : t.rip = b+405)
    (st : Base s t) (written : Wide.Prefix s i t.mem) (idx : t.reg 0 = BitVec.ofNat 64 i)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi t u (beginPair b) (fun v => v.rip = b+416 ∧
      v.reg 0 = BitVec.ofNat 64 i ∧ v.reg 8 = Pcl.offset i ∧ At s i v) := by
  have hm := mapped written safe
  unfold beginPair
  refine reg h.x h.copy2 hm pc ?_
  refine reg (b := b) h.x h.offset2 hm rfl ?_
  refine reg (b := b) h.x h.nop2 hm rfl ?_
  refine ⟨_,rfl,rfl,idx,?_,induct st written ?_ rfl⟩
  · change t.reg 0 <<< (4 : Nat) = _
    rw [idx,BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Pcl.offset,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mul_comm,Nat.mul_mod_mod]
  · intro r hr
    simp (disch := decide) only [regKeep _ hr]

private theorem jmp {a target n : Nat} {k : W} {u : Choices} {bmi : Bool} {P : State → Prop}
    (x : I.a64 = false) (inst : Scan.Decodes I a n (jump k))
    (disp : BitVec.ofNat 64 (a+n) + k = BitVec.ofNat 64 target)
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (post : P {s with rip := b+BitVec.ofNat 64 target}) :
    Scan.Runs bmi s u [quiet (b+BitVec.ofNat 64 a)] P := by
  refine Pcl.next (t := {s with rip := b+BitVec.ofNat 64 target})
    (Scan.atOffset bmi x inst hm pc ?_) ⟨_,rfl,post⟩
  change some ({s with rip := b+BitVec.ofNat 64 (a+n)+k},quiet s.rip) = _
  rw [BitVec.add_assoc,disp,pc]

theorem noGroups (h : Layout I) (hm : I.In b t.mem) (pc : t.rip = b+91)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi t u (skipGroups b) (fun v => v.rip = b+388 ∧
      v.reg 0 = BitVec.ofNat 64 0 ∧ v.mem = t.mem ∧ Stay t v) := by
  unfold skipGroups
  refine reg h.x h.zero hm pc ?_
  refine jmp (b := b) (target := 388) h.x h.skip4 rfl hm rfl ⟨rfl,?_,rfl,?_⟩
  · change W.ext (W.ext (t.reg 0) 0 32 ^^^ W.ext (t.reg 0) 0 32) 0 32 = _
    rw [BitVec.xor_self]; rfl
  · intro r hr
    exact regKeep (by decide) hr

theorem noPair (h : Layout I) (hm : I.In b t.mem) (pc : t.rip = b+400)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi t u (skip b) (fun v => v.rip = b+499 ∧ v.reg 1 = t.reg 0 ∧
      v.mem = t.mem ∧ Stay t v) := by
  unfold skip
  refine reg h.x h.restore hm pc ?_
  refine jmp (b := b) (target := 499) h.x h.skip2 rfl hm rfl ⟨rfl,rfl,rfl,?_⟩
  intro r hr
  exact regKeep (by decide) hr

private theorem jbe {a n target : Nat} {k x y : W} {u : Choices} {bmi : Bool} {P : State → Prop}
    (arch : I.a64 = false) (inst : Scan.Decodes I a n (Threshold.jump true k))
    (disp : BitVec.ofNat 64 (a+n) + k = BitVec.ofNat 64 target)
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (cond : s.reg .cf ||| s.reg .zf = Threshold.condition true x y)
    (post : P {s with rip := if x.toNat ≤ y.toNat then b+BitVec.ofNat 64 target
      else b+BitVec.ofNat 64 (a+n)}) :
    Scan.Runs bmi s u [quiet (b+BitVec.ofNat 64 a)] P := by
  refine Pcl.next (Scan.atOffset bmi arch inst hm pc ?_) ⟨_,rfl,post⟩
  change some ({s with rip := if s.reg .cf ||| s.reg .zf = 0 then b+BitVec.ofNat 64 (a+n)
    else b+BitVec.ofNat 64 (a+n)+k},quiet s.rip) = _
  rw [pc,cond,BitVec.add_assoc,disp]
  simp only [below,ite_not]

private theorem addNat {k : Nat} (len : i+k < 2^64) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 k).toNat = i+k := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt len]

theorem nextGroup (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+364)
    (idx : s.reg 8 = BitVec.ofNat 64 i) (off : s.reg 1 = Pcl.offset (i+2))
    (bound : i+8 < 2^64) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (advance b) (fun t =>
      t.rip = (if i+8 ≤ (s.reg 6).toNat then b+240 else b+388) ∧
      t.reg 0 = BitVec.ofNat 64 (i+4) ∧ t.reg 8 = BitVec.ofNat 64 (i+4) ∧
      t.reg 1 = Pcl.offset (i+4+2) ∧ t.mem = s.mem ∧ Stay s t) := by
  unfold advance
  refine reg h.x h.plus4 hm pc ?_
  refine reg (b := b) h.x h.plus64 hm rfl ?_
  refine reg (b := b) h.x h.plus8 hm rfl ?_
  refine reg (b := b) h.x h.compare4 hm rfl ?_
  refine reg (b := b) h.x h.move4 hm rfl ?_
  refine jbe (b := b) (y := s.reg 6) (x := s.reg 8+8) (target := 240) h.x h.back4 rfl hm rfl rfl
    ⟨?_,?_,?_,?_,rfl,?_⟩
  · change (if (s.reg 8+8).toNat ≤ (s.reg 6).toNat then b+240 else b+388) = _
    have x : (s.reg 8+8).toNat = i+8 := by rw [idx]; exact addNat bound
    rw [x]
  · change s.reg 8 + 4 = _
    rw [idx,BitVec.ofNat_add]; rfl
  · change s.reg 8 + 4 = _
    rw [idx,BitVec.ofNat_add]; rfl
  · change s.reg 1+64 = _
    rw [off,Pcl.offset,Pcl.offset,show 16*(i+4+2) = 16*(i+2)+64 by omega,BitVec.ofNat_add]
    rfl
  · intro r hr
    simp (disch := decide) only [regKeep _ hr]

private theorem pairIndex (k : Nat) :
    BitVec.ofNat 64 (4*k) ||| (2 : W) = BitVec.ofNat 64 (4*k+2) := by
  have eq : 4*k+2 = 4*k ||| 2 := Nat.two_pow_add_eq_or_of_lt (i := 2) (by decide) k
  rw [eq,BitVec.ofNat_or]; rfl

theorem choosePair (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+388)
    (idx : s.reg 0 = BitVec.ofNat 64 (4*i)) (bound : 4*i+2 < 2^64)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (test b) (fun t =>
      t.rip = (if 4*i+2 ≤ (s.reg 6).toNat then b+405 else b+400) ∧
      t.reg 0 = s.reg 0 ∧ t.mem = s.mem ∧ Stay s t) := by
  unfold test
  refine reg h.x h.copy hm pc ?_
  refine reg (b := b) h.x h.or hm rfl ?_
  refine reg (b := b) h.x h.cmp2 hm rfl ?_
  refine jbe (b := b) (y := s.reg 6) (x := s.reg 0 ||| 2) (target := 405) h.x h.jbe rfl hm rfl rfl
    ⟨?_,rfl,rfl,?_⟩
  · change (if (s.reg 0 ||| 2).toNat ≤ (s.reg 6).toNat then b+405 else b+400) = _
    rw [idx,pairIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  · intro r hr
    simp (disch := decide) only [regKeep _ hr]

theorem finishPair (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+479)
    (idx : s.reg 0 = BitVec.ofNat 64 i) (lt : (s.reg 6).toNat < i+4)
    (bound : i+4 < 2^64) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (endPair b) (fun t => t.rip = b+499 ∧
      t.reg 1 = BitVec.ofNat 64 (i+2) ∧ t.mem = s.mem ∧ Stay s t) := by
  unfold endPair
  refine reg h.x h.plus2 hm pc ?_
  refine reg (b := b) h.x h.plus32 hm rfl ?_
  refine reg (b := b) h.x h.four hm rfl ?_
  refine reg (b := b) h.x h.compare2 hm rfl ?_
  refine reg (b := b) h.x h.move2 hm rfl ?_
  refine jbe (b := b) (y := s.reg 6) (x := s.reg 0+4) (target := 416) h.x h.back2 rfl hm rfl rfl
    ⟨?_,?_,rfl,?_⟩
  · change (if (s.reg 0+4).toNat ≤ (s.reg 6).toNat then b+416 else b+499) = _
    have x : (s.reg 0+4).toNat = i+4 := by rw [idx]; exact addNat bound
    rw [x,ite_eq_right (Nat.not_le_of_lt lt)]
  · change s.reg 0+2 = _
    rw [idx,BitVec.ofNat_add]; rfl
  · intro r hr
    simp (disch := decide) only [regKeep _ hr]

end Artifacts.HinokiSelfCheck.ShiftedAvx
