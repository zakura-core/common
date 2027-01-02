import Artifacts.HinokiSelfCheck.ShiftedAvxSpec
import Artifacts.HinokiSelfCheck.ShiftedAvxMemory

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Pcl (offset ptr)
open Wide (Fixed Input Protected load put lanes addr half words)
structure At (s : State) (i : Nat) (t : State) : Prop where
  written : Wide.Prefix s i t.mem
  fixed : Fixed s t
  scalar : Ready t (s.reg 8) (s.reg 9)

variable {s t v : State} {i j : Nat} {b : W} {I : Image}

theorem Held.trans (h : Held s t) (k : Held t v) : Held s v :=
  fun r hr => (k r hr).trans (h r hr)

theorem small {r : Loc} (h : Protected r) : r < Loc.v 3 0 := by
  simp only [Protected,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem At.move (st : At s i t) (k : Held t v) (m : Wide.Prefix s j v.mem) : At s j v := by
  refine ⟨m,fun r hr => (k r (small hr)).trans (st.fixed r hr),?_⟩
  obtain ⟨a,b,c,d,e,f,g,h,x,y⟩ := st.scalar
  constructor <;> rw [k _ (by decide)] <;> assumption

private theorem read {r d a n : Nat} {k : W} (h : Layout I)
    (inst : Scan.Decodes I a n (load d r k)) (hd : 3 ≤ d)
    (safe : Safe I b s) (st : At s i t) (pc : t.rip = b + BitVec.ofNat 64 a)
    (addrEq : t.reg r + (t.reg 7 + k) = ptr (s.reg 7) j)
    (le : i ≤ j) (lt : j+2 ≤ (s.reg 6).toNat) (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi 1 u t = some (v,[⟨t.rip,ptr (s.reg 7) j,32,false,[]⟩]) ∧
      v.rip = b+BitVec.ofNat 64 (a+n) ∧ At s i v ∧ Input s j v d ∧ Held t v ∧
      ∀ l, l < Loc.v d 0 → v.reg l = t.reg l := by
  let p := ptr (s.reg 7) j
  let f := t.mem.word p 32
  let v := put t (b+BitVec.ofNat 64 (a+n)) d (f 0) (f 1) (f 2) (f 3)
  have one : Scan.step bmi (u 0) t = some (v,[⟨t.rip,p,32,false,[]⟩]) := by
    refine Scan.atOffset bmi h.x inst (mapped st.written safe) pc ?_
    simp only [load,Wide.addr,Micro.step,E.add,E.op2,E.c,E.reg,E.eval,Src.eval,
      Op.eval,addrEq,Nat.mod_one]
    rfl
  have held : Held t v := fun _ hr => keep hd hr
  refine ⟨v,by rw [Scan.run,one]; rfl,rfl,st.move held st.written,?_,held,?_⟩
  · have val (l : Nat) (hl : l < 4) : v.reg (.v d l) = f l := by
      have cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases cases with e|e|e|e <;> subst l <;> simp [v,put,lanes,setAll,Loc.v]
    constructor
    · rw [half,val _ (by decide),val _ (by decide)]
      exact (words t.mem (s.reg 7) j).1.trans (source st.written safe le (by omega))
    · rw [half,val _ (by decide),val _ (by decide)]
      exact (words t.mem (s.reg 7) j).2.trans (source st.written safe (by omega) (by omega))
  · intro l hl
    have ne (k : Nat) : l ≠ Loc.v d k := by
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ k))
    simp only [v,put,lanes,setAll,ne,ite_false]

private theorem write {p : Block} {r n : Nat} {k : W} (h : Layout I)
    (arith : Arithmetic I p) (inst : Scan.Decodes I (p.start+51) n (store r k))
    (hr : r < Loc.v 3 0)
    (safe : Safe I b s) (st : At s i t) (pc : t.rip = b+BitVec.ofNat 64 p.start)
    (input : Input s i t p.data) (addrEq : t.reg r + (t.reg 2 + k) = ptr (s.reg 2) i)
    (lt : i+2 ≤ (s.reg 6).toNat) (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi 11 u t = some (v,calcEvents b p.start ++
      [⟨b+BitVec.ofNat 64 (p.start+51),ptr (s.reg 2) i,32,true,[]⟩]) ∧
      v.rip = b+BitVec.ofNat 64 (p.start+51+n) ∧ At s (i+2) v ∧ Held t v ∧ KeepRight p t v := by
  obtain ⟨w,run,rip,mem,lo,hi,held,right⟩ :=
    calculate h.x arith (mapped st.written safe) pc st.scalar bmi u
  rw [input.lo] at lo
  rw [input.hi] at hi
  let q := ptr (s.reg 2) i
  let v : State := ⟨w.reg,stored w.mem q w,b+BitVec.ofNat 64 (p.start+51+n)⟩
  have dest : w.reg r + (w.reg 2+k) = q := by
    rw [held _ hr,held 2 (by decide)]
    exact addrEq
  have one : Scan.step bmi (u 10) w =
      some (v,[⟨b+BitVec.ofNat 64 (p.start+51),q,32,true,[]⟩]) := by
    refine Scan.atOffset bmi h.x inst (by rw [mem]; exact mapped st.written safe) rip ?_
    simp only [store,Wide.addr,Micro.step,E.add,E.op2,E.c,E.reg,E.eval,Src.eval,
      Op.eval,dest,rip,Nat.mod_one]
    rfl
  have last : Scan.run bmi 1 (fun j => u (j+10)) w =
      some (v,[⟨b+BitVec.ofNat 64 (p.start+51),q,32,true,[]⟩]) := by rw [Scan.run,one]; rfl
  refine ⟨v,Scan.append run last,rfl,st.move (v := v) held ?_,held,right⟩
  change Wide.Prefix s (i+2) (stored w.mem q w)
  rw [mem]
  exact extend st.written safe w lt lo hi

private theorem before (x : W) (i : Nat) :
    offset (i+2) + (x+0xffffffffffffffe0) = ptr x i := by
  rw [offset,Nat.mul_add,BitVec.ofNat_add,BitVec.add_comm _ (x+_)]
  change x + 0xffffffffffffffe0 + (offset i + 32) = _
  rw [BitVec.add_comm (offset i),← BitVec.add_assoc,BitVec.add_assoc x,show
    (0xffffffffffffffe0 : W) + 32 = 0#64 by decide,BitVec.add_zero]
  rfl

private theorem plain (x : W) (i : Nat) : offset i + (x+0) = ptr x i := by
  rw [show x + 0 = x by exact BitVec.add_zero _,BitVec.add_comm]
  rfl

theorem groupBody (h : Layout I) (safe : Safe I b s) (st : At s i t)
    (pc : t.rip = b+240) (idx : t.reg 1 = offset (i+2)) (lt : i+4 ≤ (s.reg 6).toNat)
    (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi 24 u t = some (v,(loads b (s.reg 7) i ++ first b (s.reg 2) i)
      ++ second b (s.reg 2) i) ∧ v.rip = b+364 ∧ At s (i+4) v ∧ Held t v := by
  obtain ⟨x,ax,xpc,xs,l,kx,_⟩ := read h h.loadLeft (by decide) safe st pc
    (by rw [idx,st.fixed 7 (by decide),before]) (Nat.le_refl i) (by omega) bmi u
  obtain ⟨y,ay,ypc,ys,r,ky,save⟩ := read h h.loadRight (by decide) safe xs xpc
    (j := i+2) (by rw [kx 1 (by decide),idx,xs.fixed 7 (by decide),plain])
    (by omega) lt bmi (fun j => u (j+1))
  have same : Input s i y 3 := by
    constructor
    · rw [half,save _ (by decide),save _ (by decide)]; exact l.lo
    · rw [half,save _ (by decide),save _ (by decide)]; exact l.hi
  have off : y.reg 1 = offset (i+2) := (ky 1 (by decide)).trans ((kx 1 (by decide)).trans idx)
  obtain ⟨z,az,zpc,zs,kz,save'⟩ := write h h.left h.storeLeft (by decide)
    safe ys ypc same (by rw [off,ys.fixed 2 (by decide),before]) (by omega)
    bmi (fun j => u (j+2))
  have same' : Input s (i+2) z 4 := by
    constructor
    · rw [half,save' rfl _ (by decide),save' rfl _ (by decide)]; exact r.lo
    · rw [half,save' rfl _ (by decide),save' rfl _ (by decide)]; exact r.hi
  obtain ⟨v,av,vpc,vs,kv,_⟩ := write h h.right h.storeRight (by decide)
    safe zs zpc same' (by rw [kz 1 (by decide),off,zs.fixed 2 (by decide),plain])
    lt bmi (fun j => u (j+13))
  rw [pc] at ax
  rw [xpc] at ay
  exact ⟨v,Scan.append (Scan.append (Scan.append ax ay) az) av,vpc,vs,
    ((kx.trans ky).trans kz).trans kv⟩

theorem pairBody (h : Layout I) (safe : Safe I b s) (st : At s i t)
    (pc : t.rip = b+416) (idx : t.reg 8 = offset i) (lt : i+2 ≤ (s.reg 6).toNat)
    (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi 12 u t = some (v,pair b (s.reg 7) (s.reg 2) i) ∧
      v.rip = b+479 ∧ At s (i+2) v ∧ Held t v := by
  obtain ⟨x,ax,xpc,xs,l,kx,_⟩ := read h h.loadPair (by decide) safe st pc
    (by rw [idx,st.fixed 7 (by decide),plain]) (Nat.le_refl i) lt bmi u
  obtain ⟨v,av,vpc,vs,kv,_⟩ := write h h.pair h.storePair (by decide)
    safe xs xpc l (by rw [kx 8 (by decide),idx,xs.fixed 2 (by decide),plain])
    lt bmi (fun j => u (j+1))
  rw [pc] at ax
  exact ⟨v,Scan.append ax av,vpc,vs,kx.trans kv⟩

end Artifacts.HinokiSelfCheck.ShiftedAvx
