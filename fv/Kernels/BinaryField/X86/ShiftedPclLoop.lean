import Kernels.BinaryField.X86.ShiftedPclControl

/-! Induction on the number of remaining elements. In each iteration
the indexed store preserves code, later inputs and previous outputs. -/
namespace Kernels.BinaryField.X86.ShiftedPcl
open Isa Isa.Core Machine Spec.F128 Single

open Pcl (ptr offset Room load_eq)

def events (b src dst : W) (i : Nat) : Nat → List Event
  | 0 => []
  | k+1 => (stepEvents b (ptr src i) (ptr dst i) ++ tailEvents b) ++
      events b src dst (i+1) k

structure Head (I : Image) (b src dst c d : W) (i n : Nat) (s : State) : Prop where
  hm : I.In b s.mem
  pc : s.rip = endPC b i n
  index : s.reg 0 = offset i
  limit : s.reg 6 = offset n
  source : s.reg 7 = src
  target : s.reg 2 = dst
  scalar : Scalar s c d

structure Post (I : Image) (b src dst c d : W) (i n : Nat) (s t : State) : Prop where
  image : I.In b t.mem
  pc : t.rip = b+182
  kept : Preserve s t
  result : ∀ j, i ≤ j → j < n → loadElement t.mem (ptr dst j) =
    mul (loadElement s.mem (ptr src j)) (d ++ c)
  frame : ∀ a, (∀ j, i ≤ j → j < n → ¬ Within a (ptr dst j) 16) → t.mem a = s.mem a

private theorem adjacent {I : Image} {b src dst : W} {i j n : Nat}
    (room : Room I b src dst n) (le : i < j) (lt : j < n) (a : W)
    (ha : Within a (ptr src j) 16) : ¬ Within a (ptr dst i) 16 := by
  rw [Within,room.input.addr lt] at ha
  rw [Within,room.output.addr (show i < n by omega)]
  rcases room.separated with e | sep
  · rw [e] at ha
    omega
  · unfold Apart at sep
    omega

theorem loop {I : Image} {b src dst c d : W} {i n : Nat} {s : State}
    (h : Layout I) (room : Room I b src dst n)
    (head : Head I b src dst c d i n s) (k : Nat) (count : i+k = n) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (19*k) u s = some (t,events b src dst i k) ∧ Post I b src dst c d i n s t := by
  induction k generalizing i s u with
  | zero =>
    refine ⟨s,rfl,head.hm,?_,fun _ _ _ => rfl,?_,fun _ _ => rfl⟩
    · rw [head.pc,endPC,ite_eq_left (show i = n by omega)]
    · intro j hj lt
      omega
  | succ k ih =>
    have lt : i < n := by omega
    have pc : s.rip = b+96 := by rw [head.pc,endPC,ite_eq_right (Nat.ne_of_lt lt)]
    obtain ⟨v,run,addr,mem,keep⟩ := ShiftedPcl.step h head.hm pc
      (by rw [head.source,head.index]; rfl) (by rw [head.target,head.index]; rfl)
      (room.input.align lt) (room.output.align lt) head.scalar bmi u
    have image : I.In b v.mem := by
      rw [mem]
      exact store_image head.hm room.fits (room.output.limit lt) (room.output.disjoint lt room.code) _
    obtain ⟨w,last,atEnd,stored,index,regs⟩ := tail h image addr
      ((keep 0 (by decide)).trans head.index) ((keep 6 (by decide)).trans head.limit)
      lt room.bound bmi (fun j => u (j+16))
    have kept (r : Loc) (hr : r ∉ [0,Loc.cf,Loc.of,Loc.zf,Loc.sf])
        (out : r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) : w.reg r = s.reg r :=
      (regs r hr).trans (keep r out)
    have nextHead : Head I b src dst c d (i+1) n w := by
      refine ⟨by rw [stored]; exact image,atEnd,index,?_,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
      · exact (kept 6 (by decide) (by decide)).trans head.limit
      · exact (kept 7 (by decide) (by decide)).trans head.source
      · exact (kept 2 (by decide) (by decide)).trans head.target
      · exact (kept _ (by decide) (by decide)).trans head.scalar.lo
      · exact (kept _ (by decide) (by decide)).trans head.scalar.shiftedLo
      · exact (kept _ (by decide) (by decide)).trans head.scalar.hi
      · exact (kept _ (by decide) (by decide)).trans head.scalar.shiftedHi
      · exact (kept _ (by decide) (by decide)).trans head.scalar.residue
    obtain ⟨t,rest,post⟩ := ih nextHead (by omega) (fun j => u (j+19))
    have unchanged (a : W) (out : ¬ Within a (ptr dst i) 16) : w.mem a = s.mem a := by
      rw [stored,mem,store_out _ _ _ _ (room.output.limit lt) out]
    rw [show 19*(k+1) = 19+19*k by omega,events]
    refine ⟨t,Scan.append (Scan.append run last) rest,post.image,post.pc,?_,?_,?_⟩
    · intro r hr out
      rw [post.kept r hr out]
      apply kept
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr ⊢
        exact ⟨hr.1,hr.2.2.2⟩
      · change r < 32 ∨ 88 ≤ r at out
        change r < 56 ∨ 88 ≤ r
        exact out.imp_left (fun h => Nat.lt_trans h (by decide))
    · intro j hj top
      by_cases eq : j = i
      · subst j
        have same : loadElement t.mem (ptr dst i) = loadElement w.mem (ptr dst i) := by
          apply load_eq (room.output.limit lt)
          intro a ha
          apply post.frame
          intro j low high
          rw [Within,room.output.addr lt] at ha
          rw [Within,room.output.addr high]
          omega
        rw [same,stored,mem,load_store]
      · rw [post.result j (by omega) top]
        have same : loadElement w.mem (ptr src j) = loadElement s.mem (ptr src j) := by
          apply load_eq (room.input.limit top)
          exact fun a ha => unchanged a (adjacent room (by omega) top a ha)
        rw [same]
    · intro a out
      rw [post.frame a (fun j lj uj => out j (by omega) uj),unchanged a (out i (Nat.le_refl i) lt)]

end Kernels.BinaryField.X86.ShiftedPcl
