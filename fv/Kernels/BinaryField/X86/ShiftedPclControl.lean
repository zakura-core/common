import Kernels.BinaryField.X86.ShiftedPclBody

/-! The byte offset in RAX advances by 16. RSI holds the byte length,
and the loop stops exactly when the two registers agree. -/
namespace Kernels.BinaryField.X86.ShiftedPcl
open Isa Isa.Core Machine

open Pcl (next vector put offset scale clear advance compareEnd)

def setupEvents (b : W) :=
  [quiet (b+32), quiet (b+37), quiet (b+42), quiet (b+46),
  quiet (b+50), quiet (b+55), quiet (b+60), quiet (b+64),
  quiet (b+70), quiet (b+75), quiet (b+79), quiet (b+83),
  quiet (b+87), quiet (b+91), quiet (b+93)]

def Preserve (s t : State) := ∀ r : Loc,
  r ∉ [0,1,6,Loc.cf,Loc.of,Loc.zf,Loc.sf] → (r < Loc.v 0 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

private theorem scalarStep {s : State} {u : Choices} {b : W} {I : Image} {bmi : Bool}
    {a n : Nat} {es : List Event} {P : State → Prop}
    {sets : List (Loc × E)} {undef : List Loc} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (regs sets undef))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (update s (b + BitVec.ofNat 64 (a+n)) (u 0) sets undef)
       (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x inst hm pc rfl

theorem setup {I : Image} {b : W} {s : State} (h : Layout I)
    (hm : I.In b s.mem) (pc : s.rip = b+32) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 15 u s = some (t,setupEvents b) ∧ t.rip = b+96 ∧ t.mem = s.mem ∧
      t.reg 0 = offset 0 ∧ t.reg 6 = offset (s.reg 6).toNat ∧
      Scalar t (s.reg 8) (s.reg 9) ∧ Preserve s t := by
  change Scan.Runs bmi s u (setupEvents b) (fun t => t.rip = b+96 ∧ t.mem = s.mem ∧
    t.reg 0 = offset 0 ∧ t.reg 6 = offset (s.reg 6).toNat ∧
    Scalar t (s.reg 8) (s.reg 9) ∧ Preserve s t)
  unfold setupEvents
  refine vector h.x h.scalarLo hm pc ?_
  refine vector (b := b) h.x h.scalarHi hm rfl ?_
  refine vector (b := b) h.x h.save hm rfl ?_
  refine vector (b := b) h.x h.unpack hm rfl ?_
  refine scalarStep (b := b) h.x h.imm hm rfl ?_
  refine vector (b := b) h.x h.residue hm rfl ?_
  refine vector (b := b) h.x h.duplicateScalar hm rfl ?_
  refine vector (b := b) h.x h.fold hm rfl ?_
  refine vector (b := b) h.x h.shiftScalar hm rfl ?_
  dsimp only
  rw [Single.zero_eq, Single.shift_eq]
  refine vector (b := b) h.x h.scalarMix hm rfl ?_
  refine vector (b := b) h.x h.packLo hm rfl ?_
  refine vector (b := b) h.x h.packHi hm rfl ?_
  refine scalarStep (b := b) h.x h.limit hm rfl ?_
  refine scalarStep (b := b) h.x h.reset hm rfl ?_
  refine scalarStep (b := b) h.x h.nop hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  · change W.ext ((W.ext 0x87 0 32) ^^^ W.ext 0x87 0 32) 0 32 = _
    rw [BitVec.xor_self]; rfl
  · change s.reg 6 <<< (4 : Nat) = _
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,offset,BitVec.toNat_ofNat,
      Nat.mul_comm]
  · intro r hr out
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨h0,h1,h6,cf,ofl,zf,sf⟩ := hr
    have vp (v : State) (nx a b : W) (d : Nat) (hd : d < 5) :
        (put v nx d a b).reg r = v.reg r := by
      have keep (x d i : Nat) (o : x < 32 ∨ 88 ≤ x) (hd : d < 5) (hi : i < 2) :
          x ≠ 32 + 8*d + i := by omega
      have ne (i : Nat) (hi : i < 2) : r ≠ Loc.v d i := keep r d i out hd hi
      simp (disch := decide) only [put,setAll,ne,ite_false]
    have gp (v : State) (nx : W) (c : Loc → W) :
        (update v nx c scale [Loc.of]).reg r = v.reg r ∧
        (update v nx c clear []).reg r = v.reg r ∧
        (update v nx c constant []).reg r = v.reg r ∧
        (update v nx c [] []).reg r = v.reg r := by
      simp only [update,scale,clear,constant,X86.zs,X86.logicFlags,
        List.map_cons,List.map_nil,List.cons_append,List.nil_append,setAll,
        h0,h6,cf,ofl,zf,sf,ite_false,and_self]
    simp (disch := decide) only [gp,vp]

def endPC (b : W) (i n : Nat) := if i = n then b+182 else b+96

def tailEvents (b : W) := [quiet (b+173),quiet (b+177),quiet (b+180)]

theorem tail {I : Image} {b : W} {s : State} {i n : Nat} (h : Layout I)
    (hm : I.In b s.mem) (pc : s.rip = b+173)
    (idx : s.reg 0 = offset i) (len : s.reg 6 = offset n)
    (lt : i < n) (bound : 16*n < 2^64) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 3 u s = some (t,tailEvents b) ∧ t.rip = endPC b (i+1) n ∧
      t.mem = s.mem ∧ t.reg 0 = offset (i+1) ∧
      ∀ r : Loc, r ∉ [0,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r := by
  let v := update s (b+177) (u 0) advance []
  let w := update v (b+180) (u 1) compareEnd []
  let z := {w with rip := endPC b (i+1) n}
  have one : Scan.step bmi (u 0) s = some (v,[quiet (b+173)]) := by
    rw [← pc]
    exact Scan.atOffset bmi h.x h.inc hm pc rfl
  have two : Scan.step bmi (u 1) v = some (w,[quiet (b+177)]) :=
    Scan.atOffset bmi h.x h.cmp hm rfl rfl
  have inc : v.reg 0 = offset (i+1) := by
    change s.reg 0 + 16 = _
    rw [idx,offset,offset,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
    rfl
  have eq : v.reg 6 - v.reg 0 = 0 ↔ i+1 = n := by
    rw [inc,show v.reg 6 = offset n from len,offset,offset,BitVec.toNat_eq,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,show (0 : W).toNat = 0 by rfl]
    omega
  have three : Scan.step bmi (u 2) w = some (z,[quiet (b+180)]) := by
    refine Scan.atOffset bmi h.x h.jne hm rfl ?_
    change some ((⟨w.reg,w.mem,if W.ofBool (decide (W.ofBool (decide
      (v.reg 6 - v.reg 0 = 0)) = 0)) = 0 then b+182 else b+182+0xffffffffffffffaa⟩ : State),
      quiet (b+180)) = _
    rw [BitVec.add_assoc,show (182 : W) + 0xffffffffffffffaa = 96 by decide]
    unfold z endPC
    by_cases e : i+1 = n
    · rw [decide_eq_true (eq.mpr e),ite_eq_left e]; rfl
    · rw [decide_eq_false (mt eq.mp e),ite_eq_right e]; rfl
  refine ⟨z,?_,rfl,rfl,inc,?_⟩
  · rw [Scan.run,one]
    simp only [bind,Option.bind,Scan.run,two,three,pure]
    rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨h0,cf,ofl,zf,sf⟩ := hr
    simp only [z,w,v,update,advance,compareEnd,X86.zs,X86.addFlags,X86.subFlags,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,setAll,
      h0,cf,ofl,zf,sf,ite_false]

end Kernels.BinaryField.X86.ShiftedPcl
