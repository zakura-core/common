import Callers.Hinoki.NovelBasis.LinkedLayout

namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine Kernels.BinaryField.X86

def loaded (s : State) (nx : W) (ld : Nat → W) (sets : List (Loc × E)) : State :=
  let ev := E.eval (fun _ => 0) nx s.reg ld
  ⟨setAll s.reg (sets.map fun p => (p.1,ev p.2)),s.mem,nx⟩

def regLoad (s : State) (nx d : W) (sets : List (Loc × E)) : State :=
  loaded s nx (s.mem.word (s.reg 4+d) 8) sets

variable {I : Image} {s t : State} {b : W} {a n : Nat} {u : Choices} {bmi : Bool}
  {es : List Event} {P : State → Prop}

theorem stackStep {sets : List (Loc × E)} {d : W} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (loadStack d sets))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (regLoad s (b+BitVec.ofNat 64 (a+n)) d sets)
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (⟨b+BitVec.ofNat 64 a,s.reg 4+d,8,false,[]⟩ :: es) P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  simp only [loadStack,Micro.step,Nat.mod_one,pc,List.map_nil,List.append_nil]
  rfl

theorem skipEq {d : W} (x : I.a64 = false) (inst : Scan.Decodes I a 6 (je d))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (zero : s.reg .zf = 0)
    (k : Scan.Runs bmi {s with rip := b+BitVec.ofNat 64 (a+6)}
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (quiet (b+BitVec.ofNat 64 a) :: es) P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  change some ({s with rip := if s.reg .zf = 0 then b+BitVec.ofNat 64 (a+6)
    else b+BitVec.ofNat 64 (a+6)+d},quiet s.rip) = _
  rw [ite_eq_left zero,pc]

theorem unequal {x y : W} {j k : Nat} (a : x = BitVec.ofNat 64 j) (b : y = BitVec.ofNat 64 k)
    (lt : k < j) (bound : j < 2^64) : W.ofBool (decide (x-y = 0)) = 0 := by
  have ne : x-y ≠ 0 := by
    rw [a,b,Ne,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,show (0 : W).toNat = 0 by rfl]
    omega
  rw [decide_eq_false ne]; rfl

private theorem skipAbove {d : W} {lhs rhs : W} (x : I.a64 = false)
    (inst : Scan.Decodes I a 6 (ja d)) (hm : I.In b s.mem) (pc : s.rip = b+BitVec.ofNat 64 a)
    (cond : s.reg .cf ||| s.reg .zf = Threshold.condition true lhs rhs)
    (ok : lhs.toNat ≤ rhs.toNat)
    (k : Scan.Runs bmi {s with rip := b+BitVec.ofNat 64 (a+6)}
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (quiet (b+BitVec.ofNat 64 a) :: es) P := by
  have choice : Threshold.condition true lhs rhs ≠ 0 := by
    simp only [Threshold.condition,Nat.mod_eq_of_lt lhs.isLt,Nat.mod_eq_of_lt rhs.isLt,Nat.add_zero]
    rcases Nat.lt_or_eq_of_le ok with lt | eq
    · rw [decide_eq_true lt]
      generalize decide (lhs-rhs = 0) = v
      cases v <;> decide
    · rw [BitVec.eq_of_toNat_eq eq,BitVec.sub_self]
      simp [W.ofBool]
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  let nx := b+BitVec.ofNat 64 (a+6)
  change some ({s with rip := if W.ofBool (decide (s.reg .cf ||| s.reg .zf = 0)) = 0 then nx else nx+d},quiet s.rip) = _
  rw [cond,decide_eq_false choice,pc]
  rfl

def Guarded (s t : State) := ∀ r : Loc, r ∉ [0,1,6,Loc.cf,Loc.of,Loc.sf,Loc.zf] →
  t.reg r = s.reg r

private theorem countEq (i : Nat) (lt : i < 63) :
    let x := BitVec.ofNat 64 i
    let y := W.ext (W.ext x 0 32) 0 32
    W.ext (W.ext (W.ext y 0 32 &&& 63) 0 32) 0 6 = x := by
  have ext (k : Nat) (hk : i < 2^k) : W.ext (BitVec.ofNat 64 i) 0 k = BitVec.ofNat 64 i := by
    rw [W.ext,Nat.shiftRight_zero,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt hk]
  have mask : BitVec.ofNat 64 i &&& (63 : W) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)
  simp only [ext 32 (by omega),mask,ext 6 (by omega)]

private theorem shiftEq (i : Nat) (lt : i < 63) (x : W) :
    Op.shl.eval x (BitVec.ofNat 64 i) 0 = BitVec.ofNat 64 (x.toNat*2^i) := by
  rw [Op.eval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega),
    BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]

private def front (avx : Bool) (b sp : W) :=
  [quiet (b+112),quiet (b+115),quiet (b+118),quiet (b+123),
   ⟨b+126,sp+(if avx then 8 else 0),8,false,[]⟩,
   quiet (b+BitVec.ofNat 64 (126+(if avx then 5 else 4)))]

private def back (avx : Bool) (b sp : W) :=
  let q := fun i => quiet (b+BitVec.ofNat 64 (second avx+i))
  [q 0,q 5,⟨b+BitVec.ofNat 64 (second avx+8),sp+136,8,false,[]⟩,q 16,q 22,q 26]

def guardTrace (avx : Bool) (b sp : W) := front avx b sp ++ back avx b sp

private def count (x : W) :=
  let y := W.ext (W.ext x 0 32) 0 32
  W.ext (W.ext (W.ext y 0 32 &&& 63) 0 32) 0 6

private theorem flagInv (t : State) (nx : W) (ld : Nat → W) (r : Loc) :
    (loaded t nx ld (cmp (.m 0) (.reg r))).reg .zf =
      W.ofBool (decide (ld 0 - t.reg r = 0)) := rfl

private theorem flagLen (t : State) (nx : W) (ld : Nat → W) :
    let q := loaded t nx ld (cmp (.reg 0) (.m 0))
    q.reg .cf ||| q.reg .zf = Threshold.condition true (t.reg 0) (ld 0) := rfl

theorem checkInv (t : State) (nx d : W) (r : Loc) :
    (regLoad t nx d (cmp (.m 0) (.reg r))).reg .zf =
      W.ofBool (decide (t.mem.word (t.reg 4+d) 8 0 - t.reg r = 0)) := flagInv t nx _ r

private theorem checkLen (t : State) (nx : W) :
    let q := regLoad t nx 136 (cmp (.reg 0) (.m 0))
    q.reg .cf ||| q.reg .zf = Threshold.condition true (t.reg 0) (t.mem.word (t.reg 4+136) 8 0) := flagLen t nx _

private theorem checkMax (t : State) (nx : W) (u : Loc → W) (r : Loc) :
    (update t nx u (cmp (.reg r) (.c 63)) []).reg .zf =
      W.ofBool (decide (t.reg r - 63 = 0)) := rfl

private theorem start {avx : Bool} {i len : Nat} (h : Guard I avx)
    (hm : I.In b s.mem) (pc : s.rip = b+112)
    (index : s.reg (idx avx) = BitVec.ofNat 64 i)
    (inv : s.mem.word (s.reg 4+(if avx then 8 else 0)) 8 0 = BitVec.ofNat 64 len)
    (lt : i < 63) (il : i < len) (ib : len < 2^64)
    (mode : Bool) (choices : Choices) :
    Scan.Runs mode s choices (front avx b (s.reg 4)) (fun t =>
      t.rip = b + BitVec.ofNat 64 (second avx) ∧ t.mem = s.mem ∧
      t.reg 6 = BitVec.ofNat 64 (2^i) ∧ W.ext (t.reg 1) 0 6 = BitVec.ofNat 64 i ∧ Guarded s t) := by
  have count' : count (s.reg (idx avx)) = BitVec.ofNat 64 i := by rw [index]; exact countEq i lt
  have one : Op.shl.eval 1 (count (s.reg (idx avx))) 0 = BitVec.ofNat 64 (2^i) := by
    rw [count',shiftEq i lt,show (1 : W).toNat = 1 by rfl,Nat.one_mul]
  unfold front
  refine Wide.reg h.x h.copy hm pc ?_
  refine Wide.reg (b := b) h.x h.and hm rfl ?_
  refine Wide.reg (b := b) h.x h.one hm rfl ?_
  refine Wide.reg (b := b) h.x h.shl hm rfl ?_
  refine stackStep (b := b) h.x h.inv hm rfl ?_
  refine skipEq (b := b) h.x h.panicInv hm rfl ?_ ?_
  · rw [checkInv]
    apply unequal (j := len) (k := i) _ _ il ib
    · exact inv
    · cases avx <;> exact index
  refine ⟨_,rfl,?_,rfl,one,count',?_⟩
  · cases avx <;> rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨_,h1,h6,cf,ofl,sf,zf⟩ := hr
    simp only [regLoad,loaded,update,moveIndex,mask,byCL,cmp,X86.subFlags,X86.zs,X86.logicFlags,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,setAll,
      h1,h6,cf,ofl,zf,sf,ite_false]

private theorem finish {avx : Bool} {i log : Nat} (h : Guard I avx)
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 (second avx))
    (index : s.reg (idx avx) = BitVec.ofNat 64 i)
    (size : s.mem.word (s.reg 4+136) 8 0 = BitVec.ofNat 64 (2^log))
    (count : W.ext (s.reg 1) 0 6 = BitVec.ofNat 64 i) (lt : i < log) (small : log < 63)
    (mode : Bool) (choices : Choices) :
    Scan.Runs mode s choices (back avx b (s.reg 4)) (fun t =>
      t.rip = b+BitVec.ofNat 64 (second avx+32) ∧ t.mem = s.mem ∧
      t.reg 6 = s.reg 6 ∧ t.reg 0 = BitVec.ofNat 64 (2^(i+1)) ∧ Guarded s t) := by
  let lhs := Op.shl.eval 2 (W.ext (s.reg 1) 0 6) 0
  have double : lhs = BitVec.ofNat 64 (2^(i+1)) := by
    unfold lhs
    rw [count,shiftEq i (by omega),Nat.pow_succ,Nat.mul_comm]; rfl
  have bound : lhs.toNat ≤ (s.mem.word (s.reg 4+136) 8 0).toNat := by
    have le := Nat.pow_le_pow_right (n := 2) (by decide) lt
    have fit := Nat.pow_lt_pow_right (a := 2) (by decide) (show log < 64 by omega)
    rw [double,size,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le fit)]
    exact le
  have zero : W.ofBool (decide (s.reg (idx avx) - 63 = 0)) = 0 := by
    have ne : s.reg (idx avx) - 63 ≠ 0 := by
      rw [index,Ne,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_ofNat,
        show (63 : W).toNat = 63 by rfl,show (0 : W).toNat = 0 by rfl]
      omega
    rw [decide_eq_false ne]; rfl
  unfold back
  refine Wide.reg h.x h.two hm pc ?_
  refine Wide.reg (b := b) h.x h.shl2 hm rfl ?_
  refine stackStep (b := b) h.x h.len hm rfl ?_
  refine skipAbove (b := b) h.x h.panicLen hm rfl ?_ bound ?_
  · rw [checkLen]
    congr 1 <;> rfl
  refine Wide.reg (b := b) h.x h.overflow hm rfl ?_
  refine skipEq (b := b) h.x h.panicOverflow hm rfl ?_ ?_
  · rw [checkMax]
    cases avx <;> exact zero
  refine ⟨_,rfl,rfl,rfl,rfl,double,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
  obtain ⟨h0,_,_,cf,ofl,sf,zf⟩ := hr
  simp only [regLoad,loaded,update,byCL,cmp,X86.subFlags,X86.zs,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,setAll,
    h0,cf,ofl,zf,sf,ite_false]

theorem guard {q : Config} {i : Nat} (h : Guard I q.avx) (safe : Safe I q)
    (ctx : Context q i s) (st : Stable q s.mem) (lt : i < q.log)
    (mode : Bool) (choices : Choices) :
    ∃ t, Scan.run mode 12 choices s = some (t,guardTrace q.avx q.base q.sp) ∧
      t.rip = q.base + BitVec.ofNat 64 (second q.avx+32) ∧ t.mem = s.mem ∧
      t.reg 6 = BitVec.ofNat 64 (2^i) ∧ t.reg 0 = BitVec.ofNat 64 (2^(i+1)) ∧ Guarded s t := by
  have inv : s.mem.word (s.reg 4+(if q.avx then 8 else 0)) 8 0 = BitVec.ofNat 64 q.ilen := by
    rw [ctx.stack,st.slot safe (by split <;> decide),safe.invCount]
  obtain ⟨v,first,rip,m,half,count,kept⟩ := start h (st.image safe) ctx.pc
    ctx.index inv (Nat.lt_trans lt safe.small) (Nat.lt_of_lt_of_le lt safe.il) safe.ib mode choices
  have index : v.reg (idx q.avx) = BitVec.ofNat 64 i := by
    rw [kept _ (by unfold idx; split <;> decide)]; exact ctx.index
  have size : v.mem.word (v.reg 4 + 136) 8 0 = BitVec.ofNat 64 (2^q.log) := by
    rw [m,kept 4 (by decide),ctx.stack,st.slot safe (by decide)]; exact safe.lenStack
  obtain ⟨t,tail,pc,mem,len,double,k⟩ := finish h (by rw [m]; exact st.image safe)
    rip index size count lt safe.small mode (fun j => choices (j+6))
  rw [ctx.stack] at first
  rw [kept 4 (by decide),ctx.stack] at tail
  exact ⟨t,Scan.append first tail,pc,mem.trans m,len.trans half,double,
    fun r hr => (k r hr).trans (kept r hr)⟩

end Callers.Hinoki.NovelBasis.Linked
