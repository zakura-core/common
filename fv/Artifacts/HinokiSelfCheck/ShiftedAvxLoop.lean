import Artifacts.HinokiSelfCheck.ShiftedAvxControl

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Wide (done)
variable {s t : State} {b : W} {I : Image} {i : Nat}

private structure Head (b : W) (s : State) (i : Nat) (t : State) : Prop where
  inv : At s i t
  pc : t.rip = (if i+4 ≤ (s.reg 6).toNat then b+240 else b+388)
  index : t.reg 8 = BitVec.ofNat 64 i
  off : t.reg 1 = Pcl.offset (i+2)
  exit : (s.reg 6).toNat < i+4 → t.reg 0 = BitVec.ofNat 64 i

private structure Exit (b : W) (s t : State) : Prop where
  pc : t.rip = b+388
  index : t.reg 0 = BitVec.ofNat 64 (4*((s.reg 6).toNat/4))
  written : Wide.Prefix s (4*((s.reg 6).toNat/4)) t.mem
  base : Base s t

private theorem loop (h : Layout I) (safe : Safe I b s) (head : Head b s i t)
    (k : Nat) (count : i+4*k = 4*((s.reg 6).toNat/4)) (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi (30*k) u t = some (v,groups b (s.reg 7) (s.reg 2) i k) ∧ Exit b s v := by
  induction k generalizing t i u with
  | zero =>
    have lt : (s.reg 6).toNat < i+4 := by omega
    have eq : 4*((s.reg 6).toNat/4) = i := by omega
    refine ⟨t,rfl,?_,?_,?_,head.inv.base⟩
    · rw [head.pc,ite_eq_right (Nat.not_le_of_lt lt)]
    · rw [eq]; exact head.exit lt
    · rw [eq]; exact head.inv.written
  | succ k ih =>
    have le : i+4 ≤ (s.reg 6).toNat := by omega
    have pc : t.rip = b+240 := by rw [head.pc,ite_eq_left le]
    obtain ⟨w,run,rip,inv,held⟩ := groupBody h safe head.inv pc head.off le bmi u
    have bound := safe.room.bound
    obtain ⟨v,tail,addr,rax,r8,rcx,mem,stay⟩ := nextGroup h (mapped inv.written safe) rip
      ((held 8 (by decide)).trans head.index) ((held 1 (by decide)).trans head.off)
      (by omega) bmi (fun j => u (j+24))
    rw [inv.fixed 6 (by decide)] at addr
    have next : Head b s (i+4) v := ⟨inv.stay stay mem,addr,r8,rcx,fun _ => rax⟩
    obtain ⟨z,rest,post⟩ := ih next (by omega) (fun j => u (j+30))
    rw [groups,show 30*(k+1) = 30+30*k by omega]
    exact ⟨z,Scan.append (Scan.append run tail) rest,post⟩

private theorem mainGroups (h : Layout I) (safe : Safe I b s)
    (pc : t.rip = b+(if (s.reg 6).toNat < 4 then 91 else 220))
    (mem : t.mem = s.mem) (base : Base s t) (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi (if (s.reg 6).toNat < 4 then 2 else 3 + 30*((s.reg 6).toNat/4)) u t =
      some (v,if (s.reg 6).toNat < 4 then skipGroups b else
        prepare b ++ groups b (s.reg 7) (s.reg 2) 0 ((s.reg 6).toNat/4)) ∧ Exit b s v := by
  have pre : Wide.Prefix s 0 t.mem := by rw [mem]; exact Wide.empty s
  split
  · rename_i small
    rw [ite_eq_left small] at pc
    obtain ⟨v,run,jmp,idx,m,k⟩ := noGroups h (mapped pre safe) pc bmi u
    have zero : 4*((s.reg 6).toNat/4) = 0 := by omega
    refine ⟨v,run,jmp,?_,?_,base.move k⟩
    · rw [zero]; exact idx
    · rw [zero,m]; exact pre
  · rename_i many
    rw [ite_eq_right many] at pc
    obtain ⟨v,prep,rip,idx,off,inv⟩ := prepareGroup h safe pc base pre bmi u
    have head : Head b s 0 v := by
      refine ⟨inv,?_,idx,off,?_⟩
      · rw [ite_eq_left (show 0+4 ≤ (s.reg 6).toNat by omega)]; exact rip
      · intro lt; omega
    obtain ⟨z,rest,post⟩ := loop h safe head ((s.reg 6).toNat/4) (by omega) bmi (fun j => u (j+3))
    exact ⟨z,Scan.append prep rest,post⟩

private theorem finish (h : Layout avx2) (safe : Safe avx2 b s) (base : Base s t)
    (pre : Wide.Prefix s (4*i) t.mem) (idx : t.reg 0 = BitVec.ofNat 64 (4*i))
    (pc : t.rip = if 4*i+2 ≤ (s.reg 6).toNat then b+405 else b+400)
    (count : i = (s.reg 6).toNat/4) (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi (if 4*i+2 ≤ (s.reg 6).toNat then 21 else 2) u t =
      some (v,if 4*i+2 ≤ (s.reg 6).toNat then
        (beginPair b ++ pair b (s.reg 7) (s.reg 2) (4*i)) ++ endPair b else skip b) ∧
      Post b s v := by
  split
  · rename_i yes
    rw [ite_eq_left yes] at pc
    obtain ⟨w,prep,wpc,wi,off,st⟩ := preparePair h safe pc base pre idx bmi u
    obtain ⟨v,run,rip,inv,k⟩ := pairBody h safe st wpc off yes bmi (fun j => u (j+3))
    have bound := safe.room.bound
    obtain ⟨z,last,addr,rcx,mem,stay⟩ := finishPair h (mapped inv.written safe) rip
      ((k 0 (by decide)).trans wi) (by rw [inv.fixed 6 (by decide)]; omega) (by omega)
      bmi (fun j => u (j+15))
    have final := inv.stay stay mem
    have eq : done (s.reg 6).toNat = 4*i+2 := by unfold done; omega
    refine ⟨z,Scan.append (Scan.append prep run) last,addr,?_,mapped final.written safe,
      ?_,final.fixed,final.scalar⟩
    · rw [eq]; exact rcx
    · rw [eq]; exact final.written
  · rename_i no
    rw [ite_eq_right no] at pc
    obtain ⟨z,run,addr,rcx,mem,k⟩ := noPair h (mapped pre safe) pc bmi u
    have final := base.move k
    have eq : done (s.reg 6).toNat = 4*i := by unfold done; omega
    refine ⟨z,run,addr,?_,by rw [mem]; exact mapped pre safe,?_,final.1,final.2⟩
    · rw [eq,rcx,idx]
    · rw [eq,mem]; exact pre

theorem body (hm : avx2.In b s.mem) (pc : s.rip = b+29)
    (room : Pcl.Room avx2 b (s.reg 7) (s.reg 2) (s.reg 6).toNat)
    (poly : s.mem.word (residuePtr b) 8 0 = 0x87)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (cost (s.reg 6).toNat) u s =
      some (t,events b (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧ Post b s t := by
  let safe : Safe avx2 b s := ⟨hm,room⟩
  let n := (s.reg 6).toNat
  let k := if n < 4 then 2 else 3 + 30*(n/4)
  obtain ⟨t,run,rip,mem,base⟩ := start layout hm pc poly bmi u
  obtain ⟨v,main,post⟩ := mainGroups layout safe rip mem base bmi (fun j => u (j+12))
  have bound := safe.room.bound
  obtain ⟨w,branch,addr,idx,m,stay⟩ := choosePair layout (mapped post.written safe)
    post.pc post.index (by omega) bmi (fun j => u (j+(12+k)))
  rw [post.base.1 6 (by decide)] at addr
  have pre : Wide.Prefix s (4*(n/4)) w.mem := by rw [m]; exact post.written
  obtain ⟨z,last,final⟩ := finish layout safe (post.base.move stay)
    pre (idx.trans post.index) addr rfl bmi (fun j => u (j+(12+k+4)))
  exact ⟨z,Scan.append (Scan.append (Scan.append run main) branch) last,final⟩

end Artifacts.HinokiSelfCheck.ShiftedAvx
