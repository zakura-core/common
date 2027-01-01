import Callers.Hinoki.BinaryWeights.Arithmetic
import Callers.Hinoki.BinaryWeights.Layout

namespace Callers.Hinoki.BinaryWeights
open Isa Isa.Core Machine Kernels.BinaryField.X86

def reads (pc p v : W) : Event := ⟨pc,p,8,false,[v]⟩
def args (q : Config) (bit dst : Nat) : List Event :=
  let b := q.base
  [reads (b+96) (q.sp+32) q.mask,reads (b+101) q.mask (word (q.nrows-1)),
   quiet (b+104),quiet (b+107),quiet (b+110),quiet (b+113),quiet (b+116),
   reads (b+120) (q.sp+24) q.shift,⟨b+125,q.shift,1,false,[word q.log]⟩,
   quiet (b+128),quiet (b+131),⟨b+134,q.sp,8,false,[]⟩,quiet (b+138),
   quiet (b+144),quiet (b+147),quiet (b+150),quiet (b+152),quiet (b+155),
   reads (b+157) q.dst (word dst),quiet (b+160),reads (b+163) (q.vec+16) (word q.cap),
   quiet (b+167),quiet (b+170),quiet (b+172),quiet (b+175),quiet (b+177),
   reads (b+181) (q.sp+8) q.cols,⟨b+186,q.column bit,8,false,[]⟩,
   ⟨b+190,q.column bit+8,8,false,[]⟩,quiet (b+195),⟨b+199,q.sp+16,8,false,[]⟩,
   quiet (b+204),⟨b+208,q.vec+8,8,false,[]⟩,quiet (b+212),quiet (b+215),
   ⟨b+218,q.sp-8,8,true,[]⟩]

variable {off : W} {q : Config} {I : Image} {s : State} {b : W} {u : Choices} {bmi : Bool}
    {a n : Nat} {es : List Event} {P : State → Prop}

private theorem read {p v o : W} {r d : Loc}
    (x : I.a64 = false) (inst : Scan.Decodes I a n (load d r o))
    (hm : I.In b s.mem) (pc : s.rip = b + word a)
    (addr : s.reg r + o = p) (val : s.mem.word p 8 0 = v)
    (k : Scan.Runs bmi ⟨fun l => if l = d then v else s.reg l, s.mem, b + word (a+n)⟩
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (reads (b + word a) p v :: es) P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  rw [← val,← addr,← pc]
  simp only [load,fetched,Micro.step,Nat.mod_one]
  rfl

private theorem getShift (lay : Layout I q.avx off)
    (hm : I.In q.base s.mem) (pc : s.rip = q.base + 125)
    (addr : s.reg 0 = q.shift) (val : s.mem.word q.shift 1 0 = word q.log)
    (k : Scan.Runs bmi
      ⟨fun l => if l = 1 then W.ext (word q.log) 0 32 else s.reg l, s.mem, q.base + 128⟩
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (⟨q.base+125,q.shift,1,false,[word q.log]⟩ :: es) P := by
  refine Pcl.next (Scan.atOffset bmi lay.x lay.log hm pc ?_) k
  have offset : s.reg 0 + 0 = q.shift := (BitVec.add_zero _).trans addr
  rw [← val,← offset,← pc]
  simp only [getByte,fetched,Micro.step,Nat.mod_one]
  rfl

private def loaded (s : State) (nx p : W) (sets : List (Loc × E)) : State :=
  let ev := E.eval (fun _ => 0) nx s.reg (s.mem.word p 8)
  ⟨setAll s.reg (sets.map (fun l => (l.1,ev l.2))),s.mem,nx⟩

private theorem fetch {p : W} {addr : E} {sets : List (Loc × E)}
    (x : I.a64 = false) (inst : Scan.Decodes I a n (fetched addr 8 sets false))
    (hm : I.In b s.mem) (pc : s.rip = b + word a)
    (ptr : Single.eval s (b + word (a+n)) addr = p)
    (k : Scan.Runs bmi (loaded s (b + word (a+n)) p sets) (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b + word a,p,8,false,[]⟩ :: es) P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  unfold Single.eval at ptr
  simp only [fetched,Micro.step,pc,ptr,Nat.mod_one,List.map_nil,List.append_nil]
  rfl

private theorem skip {cond : E} {delta : W} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (branch cond delta)) (hm : I.In b s.mem)
    (pc : s.rip = b + word a) (ok : Single.eval s (b + word (a+n)) cond = 0)
    (k : Scan.Runs bmi {s with rip := b + word (a+n)} (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + word a) :: es) P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  let nx := b+word (a+n)
  change some ({s with rip := if Single.eval s nx cond = 0 then nx else nx+delta},quiet s.rip) = _
  rw [ite_eq_left ok,pc]

private theorem call (lay : Layout I q.avx off)
    (hm : I.In q.base s.mem) (pc : s.rip = q.base+218) (sp : s.reg 4 = q.sp)
    (k : P ⟨fun r => if r = 4 then q.sp-8 else s.reg r,q.push s.mem,q.base + off⟩) :
    Scan.Runs bmi s u [⟨q.base+218,q.sp-8,8,true,[]⟩] P := by
  refine Pcl.next (Scan.atOffset bmi lay.x lay.call hm pc ?_) ⟨_,rfl,k⟩
  let d := off - 223
  have addr : q.ret+d = q.base + off := by
    unfold Config.ret d
    rw [BitVec.add_assoc,BitVec.add_comm _ (off - _),BitVec.sub_add_cancel]
  simp only [direct,X86.pushWord,Micro.step,Nat.mod_one]
  change some ((⟨fun l => if l = 4 then s.reg 4-8 else s.reg l,
    s.mem.write (s.reg 4-8) 8 [q.ret],q.ret+d⟩ : State),(⟨s.rip,s.reg 4-8,8,true,[]⟩ : Event)) = _
  rw [addr,pc,sp]; rfl

private theorem skipCol {cx : W} (lay : Layout I q.avx off)
    (hm : I.In q.base s.mem) (pc : s.rip = q.base+134)
    (sp : s.reg 4 = q.sp) (v : s.reg 0 = cx)
    (ok : Op.eqz.eval (borrow cx (s.mem.word q.sp 8 0)) 0 0 = 0)
    (k : Scan.Runs bmi {loaded s (q.base+138) q.sp (cmp (.reg 0) (.m 0)) with rip := q.base+144}
      (fun j => u (j+1+1)) es P) :
    Scan.Runs bmi s u (⟨q.base+134,q.sp,8,false,[]⟩ :: quiet (q.base+138) :: es) P := by
  refine fetch (b := q.base) lay.x lay.checkCol hm pc ((BitVec.add_zero _).trans sp) ?_
  refine skip (b := q.base) lay.x lay.panicCol hm rfl ?_ k
  simp (disch := decide) only [Single.eval, loaded, cmp, X86.subFlags,X86.zs, E.op1,E.op2,E.reg,E.m,E.c,E.eval,Src.eval,E.sub,Loc.cf,Loc.zf,Loc.sf,Loc.of,List.map_cons,List.map_nil,setAll,ite_eq_right,ite_true,v]
  exact ok

private theorem testAbove {d : W} {r : Loc} {x y : W} (xi : I.a64 = false)
    (cmpI : Scan.Decodes I a 3 (regs (cmp (.reg 6) (.reg r))))
    (jmp : Scan.Decodes I (a+3) 2 (branch above d))
    (hm : I.In b s.mem) (pc : s.rip = b+word a)
    (hx : s.reg 6 = x) (hy : s.reg r = y)
    (ok : Op.eqz.eval (borrow x y ||| W.ofBool (decide (x-y = 0))) 0 0 = 0)
    (k : Scan.Runs bmi {update s (b+word (a+3)) (u 0) (cmp (.reg 6) (.reg r)) [] with
        rip := b+word (a+3+2)} (fun j => u (j+1+1)) es P) :
    Scan.Runs bmi s u (quiet (b+word a) :: quiet (b+word (a+3)) :: es) P := by
  refine Wide.reg (b := b) xi cmpI hm pc ?_
  refine skip (b := b) xi jmp hm rfl ?_ k
  simp (disch := decide) only [Single.eval,above,update,cmp,X86.subFlags,X86.zs,
    E.op1,E.op2,E.reg,E.c,E.eval,Src.eval,E.sub,E.or,E.trunc,Loc.cf,Loc.zf,Loc.sf,Loc.of,
    List.map_cons,List.map_nil,List.append_nil,setAll,ite_eq_right,ite_true,hx,hy]
  exact ok

set_option maxHeartbeats 550000 in
set_option maxRecDepth 7000 in
theorem invoke {bit len dst : Nat} (lay : Layout I q.avx off) (h : Fixed q)
    (bound : Bounds q bit len dst) (hd : Head q bit len s) (hdr : Header q s.mem)
    (data : Inputs q s.mem) (dstVal : s.mem.word q.dst 8 0 = word dst)
    (hm : I.In q.base s.mem) (mode : Bool) (choices : Choices) :
    Scan.Runs mode s choices (args q bit dst) (fun t => Invoke q bit len dst s t off) := by
  let ri := word (q.nrows-1) &&& s.reg 14
  let left := s.reg 12 - ri
  let chosen := Op.mux.eval (Op.eqz.eval (borrow left (s.reg 3)) 0 0) (s.reg 3) left
  let ci := Op.shr.eval (s.reg 14) (W.ext (W.ext (word q.log) 0 32) 0 6) 0
  have row : ri = word (q.row bit) := by unfold ri; rw [hd.bitReg]; exact rowEq h bound
  have count : chosen = word (q.count bit len) := by
    unfold chosen left; rw [row,hd.length,hd.rows]; exact countEq h bound
  have col : ci = word (q.col bit) := by unfold ci; rw [hd.bitReg]; exact colEq h bound
  have fitRow : q.count bit len + q.row bit ≤ q.nrows := by
    have := q.row_lt bit; unfold Config.count; omega
  have fitDst : dst + q.count bit len ≤ q.cap := by
    have := bound.slots; unfold Config.count; omega
  have colPtr (d : W) : (ci <<< (4 : Nat)) + (q.cols + d) = q.column bit + d := by
    rw [col,← BitVec.add_assoc,scaleEq]; rfl
  unfold args
  refine read (b := q.base) lay.x lay.maskPtr hm hd.pc (congrArg (· + 32) hd.stack) hdr.mask ?_
  refine read (b := q.base) lay.x lay.mask hm rfl (BitVec.add_zero q.mask) data.mask ?_
  refine Wide.reg (b := q.base) lay.x lay.row hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.rows hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.rest hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.compareLen hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.count hm rfl ?_
  refine read (b := q.base) lay.x lay.logPtr hm rfl (congrArg (· + 24) hd.stack) hdr.shift ?_
  refine getShift lay hm rfl rfl data.shift ?_
  refine Wide.reg (b := q.base) lay.x lay.bit hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.col hm rfl ?_
  refine skipCol (cx := ci) lay hm rfl hd.stack rfl ?_ ?_
  · change Op.eqz.eval (borrow ci (s.mem.word q.sp 8 0)) 0 0 = 0
    rw [col,hdr.ncols]; exact columnOk h bound
  refine Wide.reg (b := q.base) lay.x lay.copyLen hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.endRow hm rfl ?_
  refine skip (b := q.base) lay.x lay.carryRow hm rfl ?_ ?_
  · change (Op.carry 64).eval chosen ri 0 = 0
    rw [count,row]; exact noCarry (Nat.lt_of_le_of_lt fitRow h.smallRows)
  refine testAbove (b := q.base) (r := 12) (x := chosen+ri) (y := s.reg 12) lay.x
    lay.cmpRow lay.panicRow hm rfl rfl rfl ?_ ?_
  · rw [row,count,hd.rows]; exact notAbove fitRow h.smallRows
  refine read (b := q.base) lay.x lay.dst hm rfl ((BitVec.add_zero _).trans hd.dst) dstVal ?_
  refine Wide.reg (b := q.base) lay.x lay.copyDst hm rfl ?_
  refine read (b := q.base) lay.x lay.cap hm rfl (congrArg (· + 16) hd.vec) data.cap ?_
  refine Wide.reg (b := q.base) lay.x lay.endDst hm rfl ?_
  refine skip (b := q.base) lay.x lay.carryDst hm rfl ?_ ?_
  · change (Op.carry 64).eval (word dst) chosen 0 = 0
    rw [count]; exact noCarry (Nat.lt_of_le_of_lt fitDst h.smallCap)
  refine testAbove (b := q.base) (r := 8) (x := word dst+chosen) (y := word q.cap) lay.x
    lay.cmpDst lay.panicDst hm rfl rfl rfl ?_ ?_
  · rw [count]; exact notAbove fitDst h.smallCap
  refine Wide.reg (b := q.base) lay.x lay.colOffset hm rfl ?_
  refine read (b := q.base) lay.x lay.colPtr hm rfl (congrArg (· + 8) hd.stack) hdr.cols ?_
  refine fetch (b := q.base) lay.x lay.lower hm rfl ((colPtr 0).trans (BitVec.add_zero _)) ?_
  refine fetch (b := q.base) lay.x lay.upper hm rfl (colPtr 8) ?_
  refine Wide.reg (b := q.base) lay.x lay.rowOffset hm rfl ?_
  refine fetch (b := q.base) lay.x lay.src hm rfl (congrArg (· + 16) hd.stack) ?_
  refine Wide.reg (b := q.base) lay.x lay.dstOffset hm rfl ?_
  refine fetch (b := q.base) lay.x lay.out hm rfl (congrArg (· + 8) hd.vec) ?_
  refine Wide.reg (b := q.base) lay.x lay.len hm rfl ?_
  refine Wide.reg (b := q.base) lay.x lay.equal hm rfl ?_
  refine call lay hm rfl hd.stack ⟨rfl,rfl,?_,?_,count,rfl,?_,rfl,count,?_⟩
  · change (ri <<< (4 : Nat)) + s.mem.word (q.sp+16) 8 0 = _
    rw [row,hdr.rows,scaleEq]; rfl
  · change (word dst <<< (4 : Nat)) + s.mem.word (q.vec+8) 8 0 = _
    rw [data.slots,scaleEq]; rfl
  · let p := q.column bit
    change s.mem.word (p+8) 8 0 ++ s.mem.word p 8 0 = Single.loadElement s.mem p
    simp only [Single.loadElement,Mem.word,Nat.mul_zero,BitVec.add_zero]; rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Callers.Hinoki.BinaryWeights
