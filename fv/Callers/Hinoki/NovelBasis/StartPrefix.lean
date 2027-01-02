import Callers.Hinoki.NovelBasis.StartInitRun
import Callers.Hinoki.NovelBasis.StackRestore

namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

def prefixEvents (b sp p : W) :=
  ((Stack.events b sp ++ testEvents b sp) ++ seedEvents b sp p) ++ [quiet (b+47),quiet (b+50)]

def seeded (s : State) (sp p : W) := seed (Stack.saves s sp) p (s.reg 8) (s.reg 9)

structure Prepared (I : Image) (avx : Bool) (b sp p : W) (s v : State) : Prop where
  pc : v.rip = b+56+(if s.reg 6 = 0 then jz avx else 0)
  image : I.In b v.mem
  mem : v.mem = seeded s sp p
  stack : v.reg 4 = sp
  lim : v.reg (limit avx) = s.reg 6
  arg : v.reg 7 = s.reg 7
  mx : v.reg Loc.mxcsr = s.reg Loc.mxcsr
  hi : v.reg 1 = s.reg 1
  lo : v.reg 2 = s.reg 2

theorem prefixRun {I : Image} {b sp p : W} {avx : Bool} {s : State}
    (d : Layout I avx) (r : Stack.Room I b sp) (sr : SeedRoom I b p)
    (hm : I.In b s.mem) (pc : s.rip = b) (stack : s.reg 4 = sp+120)
    (len : (Stack.saves s sp).word (sp+136) 8 0 ≠ 0)
    (dest : (Stack.saves s sp).word (sp+128) 8 0 = p)
    (bmi : Bool) (u : Choices) :
    ∃ v, Scan.run bmi 15 u s = some (v,prefixEvents b sp p) ∧ Prepared I avx b sp p s v := by
  obtain ⟨t,run,a⟩ := Stack.start d.stack r hm pc stack bmi u
  obtain ⟨w,test,wp,wm,wk⟩ := guard d a.image a.pc a.stack
    (by rw [a.mem]; exact len) bmi (fun i => u (i+7))
  obtain ⟨y,seedRun',yp,ym,yi,yl,yk⟩ := seedRun d sr (by rw [wm]; exact a.image) wp
    (by rw [wk 4 (by decide),a.stack]) (by rw [wm,a.mem]; exact dest) bmi (fun i => u (i+9))
  obtain ⟨v,check,addr,vm,vk⟩ := MulScalarInto.zeroCheck (a := 47) d.stack.x d.test d.zero
    yi yp bmi (fun i => u (i+13))
  rw [yp] at check
  have ne (l : Loc) (lt : l = 1 ∨ l = 2 ∨ l = 4 ∨ l = 6 ∨ l = 7 ∨ l = Loc.mxcsr) :
      l ≠ limit avx := by
    rcases lt with h|h|h|h|h|h <;> subst l <;> cases avx <;> decide
  have sl : y.reg 6 = s.reg 6 := by
    rw [yk 6 (by decide) (ne _ (by simp)),wk 6 (by decide),a.keep 6 (by decide)]
  rw [sl] at addr
  refine ⟨v,Scan.append (Scan.append (Scan.append run test) seedRun') check,addr,
    by rw [vm]; exact yi,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [vm,ym,wm,a.mem,wk 8 (by decide),wk 9 (by decide),a.keep 8 (by decide),
      a.keep 9 (by decide)]; rfl
  · rw [vk 4 (by decide),yk 4 (by decide) (ne _ (by simp)),wk 4 (by decide),a.stack]
  · rw [vk _ (by cases avx <;> decide),yl,wk 6 (by decide),a.keep 6 (by decide)]
  all_goals rw [vk _ (by decide),yk _ (by decide) (ne _ (by simp)),wk _ (by decide),
    a.keep _ (by decide)]

end Callers.Hinoki.NovelBasis.Start
