import Callers.Hinoki.BinaryWeights.Arithmetic
import Callers.Hinoki.BinaryWeights.Layout
import Callers.Hinoki.BinaryWeights.Memory

namespace Callers.Hinoki.BinaryWeights
open Isa Isa.Core Machine Kernels.BinaryField.X86

variable {off : W} {q : Config} {s z t : State} {bit len dst : Nat} {I : Image}

def tail (q : Config) : List Event :=
  [⟨q.base+223,q.dst,8,true,[]⟩,quiet (q.base+226),quiet (q.base+229),quiet (q.base+232)]

def after (q : Config) (bit len dst : Nat) (m : Mem) :=
  m.write q.dst 8 [word (dst + q.count bit len)]

theorem chunkBounds (b : Bounds q bit len dst) : Bounds q bit (q.count bit len) dst := by
  have := b.fits
  have := b.cols
  have := b.slots
  refine ⟨b.progress,?_,?_,?_⟩ <;> unfold Config.count <;> omega

private theorem ptrSame (h : Fixed q) (b : Bounds q bit len dst)
    (r : Returned q bit len dst s z) (ptr : s.mem.word q.dst 8 0 = word dst) :
    z.mem.word q.dst 8 0 = word dst := by
  refine Eq.trans ?_ ptr
  have lt : dst < q.cap := by have := b.slots; have := b.positive; omega
  have := (chunkBounds b).slots
  have lim := h.dstFit
  have d := h.dstStack
  have e := h.dstArray
  unfold Apart at d e
  apply Abi.word_congr
  intro k hk _
  apply r.frame
  · rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · rw [Within,Config.out,h.slots.addr lt,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

private theorem written (m : Mem) (p v : W) : (m.write p 8 [v]).word p 8 0 = v := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega),Mem.write,BitVec.add_comm p,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  rw [Nat.mul_zero,Nat.zero_add]

private theorem frame (h : Fixed q) (r : Returned q bit len dst s z) :
    Frame q dst (q.count bit len) s.mem (after q bit len dst z.mem) := by
  intro a st arr d
  exact (SliceGuard.write_out _ _ _ _ h.dstFit d).trans (r.frame a st arr)

private theorem result (h : Fixed q) (b : Bounds q bit len dst)
    (r : Returned q bit len dst s z) (j : Nat) (lt : j < q.count bit len) :
    Single.loadElement (after q bit len dst z.mem) (q.out (dst+j)) =
      q.product s.mem (bit+j) := by
  have fit : dst+j < q.cap := by have := (chunkBounds b).slots; omega
  have same : Single.loadElement (after q bit len dst z.mem) (q.out (dst+j)) =
      Single.loadElement z.mem (q.out (dst+j)) := by
    apply Pcl.load_eq (h.slots.limit fit)
    intro a ha
    have inside := h.slots.inside fit ha
    have sep := h.dstArray
    unfold Apart at sep
    unfold Within at inside
    apply SliceGuard.write_out _ _ _ _ h.dstFit
    unfold Within; omega
  obtain ⟨row,col⟩ := sameCol lt
  have eq := r.result j lt
  rw [Config.out,Config.src,shifted,shifted] at eq
  rw [same,Config.out,eq,Config.product,Config.src,Config.column,Config.column,row,col]

private def updated (q : Config) (bit len dst : Nat) (z : State) : State :=
  let ev := E.eval (fun _ => 0) (q.base+226) z.reg (z.mem.word q.dst 8)
  ⟨setAll z.reg (advance.sets.map (fun p => (p.1,ev p.2))),after q bit len dst z.mem,q.base+226⟩

private theorem bump (l : Layout I q.avx off) (hm : I.In q.base z.mem)
    (pc : z.rip = q.ret) (d : z.reg 15 = q.dst)
    (val : z.mem.word q.dst 8 0 = word dst) (count : z.reg 13 = word (q.count bit len))
    {es : List Event} {bmi : Bool} {u : Choices} {P : State → Prop}
    (k : Scan.Runs bmi (updated q bit len dst z) (fun i => u (i+1)) es P) :
    Scan.Runs bmi z u (⟨q.base+223,q.dst,8,true,[]⟩ :: es) P := by
  refine Pcl.next (Scan.atOffset bmi l.x l.update hm pc ?_) k
  have addr : z.reg 15 + 0 = q.dst := (BitVec.add_zero _).trans d
  have step : z.mem.word q.dst 8 0 + z.reg 13 = word (dst+q.count bit len) := by
    rw [val,count,word,BitVec.ofNat_add]
  simp only [advance,ptr,Micro.step,Nat.mod_one,E.add,E.op2,E.reg,E.m,E.c,E.eval,Src.eval,
    Op.eval,addr,pc,List.map_cons,List.map_nil,List.append_nil,ite_true,step]
  rfl

private theorem check (l : Layout I q.avx off) (hm : I.In q.base t.mem)
    (pc : t.rip = q.base+232) {n : Nat} (le : n ≤ len) (fit : len < 2^64)
    (flag : t.reg .zf = W.ofBool (decide (word len - word n = 0)))
    {bmi : Bool} {u : Choices} {P : State → Prop}
    (k : P {t with rip := if n = len then q.base+238 else q.base+96}) :
    Scan.Runs bmi t u [quiet (q.base+232)] P := by
  refine Pcl.next (Scan.atOffset bmi l.x l.repeatLoop hm pc ?_) ⟨_,rfl,k⟩
  let nx := q.base+238
  change some ({t with rip := if W.ofBool (decide (t.reg .zf = 0)) = 0
    then nx else nx+0xffffffffffffff72},quiet t.rip) = _
  have back : nx + 0xffffffffffffff72 = q.base+96 := by unfold nx; rw [BitVec.add_assoc]; rfl
  rw [pc,back,flag,ofSub le fit]
  by_cases eq : n = len
  · rw [ite_eq_left eq,eq,Nat.sub_self]; rfl
  · have ne : word (len-n) ≠ 0 := by
      rw [Ne,BitVec.toNat_eq,BitVec.toNat_ofNat,show (0 : W).toNat = 0 by rfl]; omega
    rw [ite_eq_right eq,decide_eq_false ne]; rfl

structure More (q : Config) (bit len dst : Nat) (s t : State) : Prop where
  stack : t.reg 4 = q.sp
  mx : t.reg Loc.mxcsr = s.reg Loc.mxcsr
  dstNow : t.mem.word q.dst 8 0 = word (dst+q.count bit len)
  result : ∀ j, j < q.count bit len →
    Single.loadElement t.mem (q.out (dst+j)) = q.product s.mem (bit+j)
  frame : Frame q dst (q.count bit len) s.mem t.mem
  stop : q.count bit len = len → t.rip = q.base+238
  go : q.count bit len ≠ len → Head q (bit+q.count bit len) (len-q.count bit len) t


theorem advanceRun (l : Layout I q.avx off) (h : Fixed q) (b : Bounds q bit len dst)
    (hd : Head q bit len s) (ptr : s.mem.word q.dst 8 0 = word dst)
    (r : Returned q bit len dst s z) (ro : ReadOnly q q.base I.bytes.length)
    (hm : I.In q.base s.mem) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi z u (tail q) (More q bit len dst s) := by
  have st : Frame q dst (q.count bit len) s.mem z.mem := fun a hs ha _ => r.frame a hs ha
  have hm1 := (st.stable h (chunkBounds b)).image ro hm
  have hm2 := ((frame h r).stable h (chunkBounds b)).image ro hm
  have le : q.count bit len ≤ len := Nat.min_le_right _ _
  have fit : len < 2^64 := by have := b.fits; omega
  have dest := (r.kept 15 (by decide)).trans hd.dst
  have bitEq := (r.kept 14 (by decide)).trans hd.bitReg
  have lenEq := (r.kept 3 (by decide)).trans hd.length
  unfold tail
  refine bump l hm1 r.pc dest (ptrSame h b r ptr) r.count ?_
  refine Wide.reg (b := q.base) l.x l.nextBit hm2 rfl ?_
  refine Wide.reg (b := q.base) l.x l.nextLen hm2 rfl ?_
  refine check l hm2 rfl le fit ?_ ?_
  · change W.ofBool (decide (z.reg 3 - z.reg 13 = 0)) = _
    rw [lenEq,r.count]
  refine ⟨r.stack,r.kept _ (by decide),written _ _ _,result h b r,frame h r,?_,?_⟩
  · intro stop; exact ite_eq_left stop
  · intro go
    refine ⟨ite_eq_right go,r.stack,?_,?_,(r.kept 12 (by decide)).trans hd.rows,
      (r.kept 5 (by decide)).trans hd.vec,dest⟩
    · change z.reg 14 + z.reg 13 = _
      rw [bitEq,r.count,BitVec.ofNat_add]
    · change z.reg 3 - z.reg 13 = _
      rw [lenEq,r.count]; exact ofSub le fit

end Callers.Hinoki.BinaryWeights
