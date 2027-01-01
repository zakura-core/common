import Artifacts.HinokiSelfCheck.ShiftedAvxBlock

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Wide (Fixed Stay Protected protected_kept put lanes vector word_eq reg regKeep)
open Kernels.BinaryField.ShiftedScalar
set_option maxRecDepth 8000
set_option maxHeartbeats 200000

def Base (s t : State) := Fixed s t ∧ Ready t (s.reg 8) (s.reg 9)

variable {s t v : State} {b : W} {I : Image} {i : Nat}

theorem Base.move (st : Base s t) (k : Stay t v) : Base s v := by
  refine ⟨fun r hr => (k r (protected_kept hr)).trans (st.1 r hr),?_⟩
  obtain ⟨a,b,c,d,e,f,g,h,x,y⟩ := st.2
  constructor <;> rw [k _ (by decide)] <;> assumption

theorem At.base (st : At s i t) : Base s t := ⟨st.fixed,st.scalar⟩

theorem At.stay (st : At s i t) (k : Stay t v) (m : v.mem = t.mem) : At s i v := by
  have h := st.base.move k
  exact ⟨by rw [m]; exact st.written,h.1,h.2⟩

private theorem initKeep {d r : Nat} {nx x y z w : W} (hr : r < 32) :
    (put s nx d x y z w).reg r = s.reg r := by
  have ne (i : Nat) : r ≠ Loc.v d i := by
    change r ≠ 32+8*d+i
    omega
  simp only [put,lanes,setAll,ne,ite_false]


private theorem loadResidue {u : Choices} {bmi : Bool} {es : List Event} {P : State → Prop}
    (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+49)
    (constant : s.mem.word (residuePtr b) 8 0 = 0x87)
    (k : Scan.Runs bmi (put s (b+58) 2 0x87 0x87 0x87 0x87)
       (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b+49,residuePtr b,8,false,[]⟩ :: es) P := by
  refine Pcl.next (Scan.atOffset bmi h.x h.residue hm pc ?_) k
  have eq : b + BitVec.ofNat 64 (49+9) + (ShiftedImages.residue - (ShiftedImages.avx2PC + 58)) = residuePtr b := by
    rw [BitVec.add_assoc]; rfl
  simp only [broadcast,Micro.step,E.add,E.op2,E.c,E.eval,Src.eval,Op.eval,eq,pc,Nat.mod_one]
  change some (put s (b+58) 2 (s.mem.word (residuePtr b) 8 0)
    (s.mem.word (residuePtr b) 8 0) (s.mem.word (residuePtr b) 8 0)
    (s.mem.word (residuePtr b) 8 0),_) = _
  rw [constant]; rfl

private theorem branch {u : Choices} {bmi : Bool} {P : State → Prop}
    (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+85)
    (flag : W.ofBool (decide (s.reg .cf = 0)) = Threshold.condition false (s.reg 6) 4)
    (post : P {s with rip := b + if (s.reg 6).toNat < 4 then 91 else 220}) :
    Scan.Runs bmi s u [quiet (b+85)] P := by
  refine Pcl.next (Scan.atOffset bmi h.x h.jae hm pc ?_) ⟨_,rfl,post⟩
  change some ({s with rip := if W.ofBool (decide (s.reg .cf = 0)) = 0
      then b+91 else b+91+129}, quiet s.rip) = _
  rw [pc,flag,BitVec.add_assoc]
  simp only [Threshold.ae, show (4 : W).toNat = 4 by rfl]
  split <;> rfl

private theorem compare4 (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+81)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u [quiet (b+81),quiet (b+85)] (fun t =>
      t.rip = b+(if (s.reg 6).toNat < 4 then 91 else 220) ∧ t.mem = s.mem ∧ Stay s t) := by
  refine reg (b := b) h.x h.cmp4 hm pc ?_
  refine branch (b := b) h hm rfl rfl ⟨rfl,rfl,?_⟩
  intro r hr
  exact regKeep (by decide) hr

theorem start (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b+29)
    (constant : s.mem.word (residuePtr b) 8 0 = 0x87)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (init b) (fun t => t.rip = b+(if (s.reg 6).toNat < 4 then 91 else 220) ∧
      t.mem = s.mem ∧ Base s t) := by
  unfold init
  refine vector h.x h.lo hm pc ?_
  refine vector (b := b) h.x h.hi hm rfl ?_
  refine vector (b := b) h.x h.unpack hm rfl ?_
  refine vector (b := b) h.x h.insert hm rfl ?_
  refine loadResidue (b := b) h hm rfl constant ?_
  refine vector (b := b) h.x h.cross hm rfl ?_
  refine vector (b := b) h.x h.leftShift hm rfl ?_
  dsimp only
  simp only [word_eq,Single.zero_eq]
  refine vector (b := b) h.x h.combine hm rfl ?_
  refine vector (b := b) h.x h.pack0 hm rfl ?_
  refine vector (b := b) h.x h.pack1 hm rfl ?_
  apply show ∀ t : State, t.mem = s.mem → t.rip = b+81 → Base s t →
      Scan.Runs bmi t _ [quiet (b+81),quiet (b+85)] (fun v =>
        v.rip = b+(if (s.reg 6).toNat < 4 then 91 else 220) ∧ v.mem = s.mem ∧ Base s v)
      from fun t m pc' st => by
        obtain ⟨z,run,q,k,keep⟩ := compare4 h (by rw [m]; exact hm) pc' bmi _
        rw [st.1 6 (by decide)] at q
        exact ⟨z,run,q,k.trans m,st.move keep⟩
  · rfl
  · rfl
  constructor
  · intro r hr
    have lt : r < 32 := by
      simp only [Protected,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    simp only [initKeep lt]
  · have low : (cl (s.reg 9) 0x87).1 ^^^ 0#64 = c0 (s.reg 9) := BitVec.xor_zero
    have high : (cl (s.reg 9) 0x87).2 ^^^ s.reg 8 = c1 (s.reg 8) (s.reg 9) :=
      BitVec.xor_comm _ _
    exact ⟨rfl,low,rfl,high,rfl,low,rfl,high,rfl,rfl⟩

end Artifacts.HinokiSelfCheck.ShiftedAvx
