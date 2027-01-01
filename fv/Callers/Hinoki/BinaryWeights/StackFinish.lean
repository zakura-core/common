import Callers.Hinoki.BinaryWeights.StackStart

namespace Callers.Hinoki.BinaryWeights.Stack
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis

variable {I : Image} {b sp : W} {s t : State}

def finishEvents (b sp : W) (s : State) : List Event :=
  [quiet (b+238),⟨b+242,sp+40,8,false,[s.reg 3]⟩,⟨b+243,sp+48,8,false,[s.reg 12]⟩,
    ⟨b+245,sp+56,8,false,[s.reg 13]⟩,⟨b+247,sp+64,8,false,[s.reg 14]⟩,
    ⟨b+249,sp+72,8,false,[s.reg 15]⟩,⟨b+251,sp+80,8,false,[s.reg 5]⟩,⟨b+252,sp+88,8,false,[]⟩]

private theorem same (m : Mem) (i : Nat) (x : W) :
    (NovelBasis.Stack.write m sp i x).word (NovelBasis.Stack.loc sp i) 8 0 = x :=
  NovelBasis.Stack.read_same _ _ _

theorem finish (d : Layout I) (r : Room I b sp) (hm : I.In b t.mem)
    (pc : t.rip = b+238) (input : s.reg 4 = sp+88) (stack : t.reg 4 = sp)
    (mx : t.reg Loc.mxcsr = s.reg Loc.mxcsr)
    (keep : ∀ a, Within a (sp+40) 56 → t.mem a = saves s sp a)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 8 u t = some (z,finishEvents b sp s) ∧
      NovelBasis.Stack.Restored s z ∧ z.mem = t.mem := by
  have read (i : Nat) (lo : 40 ≤ i) (hi : i ≤ 88) :
      t.mem.word (sp+BitVec.ofNat 64 i) 8 0 =
      (saves s sp).word (NovelBasis.Stack.loc (sp-32) (32+i)) 8 0 := by
    rw [shifted]
    apply Abi.word_congr
    intro j hj _
    have := r.high
    apply keep
    simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat,show (40 : W).toNat = 40 by rfl]
    omega
  have h3 : t.mem.word (sp+40) 8 0 = s.reg 3 := by
    refine (read 40 (by decide) (by decide)).trans ?_
    simp only [saves,NovelBasis.Stack.saves,same,Nat.reduceAdd]
  have h12 : t.mem.word (sp+48) 8 0 = s.reg 12 := by
    refine (read 48 (by decide) (by decide)).trans ?_
    simp (disch := decide) only [saves,NovelBasis.Stack.saves,same,Nat.reduceAdd,
      NovelBasis.Stack.read_other r.space.fits]
  have h13 : t.mem.word (sp+56) 8 0 = s.reg 13 := by
    refine (read 56 (by decide) (by decide)).trans ?_
    simp (disch := decide) only [saves,NovelBasis.Stack.saves,same,Nat.reduceAdd,
      NovelBasis.Stack.read_other r.space.fits]
  have h14 : t.mem.word (sp+64) 8 0 = s.reg 14 := by
    refine (read 64 (by decide) (by decide)).trans ?_
    simp (disch := decide) only [saves,NovelBasis.Stack.saves,same,Nat.reduceAdd,
      NovelBasis.Stack.read_other r.space.fits]
  have h15 : t.mem.word (sp+72) 8 0 = s.reg 15 := by
    refine (read 72 (by decide) (by decide)).trans ?_
    simp (disch := decide) only [saves,NovelBasis.Stack.saves,same,Nat.reduceAdd,
      NovelBasis.Stack.read_other r.space.fits]
  have h5 : t.mem.word (sp+80) 8 0 = s.reg 5 := by
    refine (read 80 (by decide) (by decide)).trans ?_
    simp (disch := decide) only [saves,NovelBasis.Stack.saves,same,Nat.reduceAdd,
      NovelBasis.Stack.read_other r.space.fits]
  have ret : t.mem.word (sp+88) 8 0 = s.mem.word (s.reg 4) 8 0 := by
    rw [input]
    refine (read 88 (by decide) (by decide)).trans ?_
    simp (disch := decide) only [saves,NovelBasis.Stack.saves,Nat.reduceAdd,
      NovelBasis.Stack.read_other r.space.fits]
    exact congrArg (fun p => s.mem.word p 8 0) (shifted sp 88)
  change Scan.Runs bmi t u (finishEvents b sp s) (fun z => NovelBasis.Stack.Restored s z ∧ z.mem = t.mem)
  unfold finishEvents
  rw [← h3,← h12,← h13,← h14,← h15,← h5]
  refine NovelBasis.Stack.regStep (b := b) d.x d.free hm pc ?_
  refine End.popStep (base := b) d.x d.pop3 hm rfl (congrArg (· + (40 : W)) stack) ?_
  refine End.popStep (base := b) d.x d.pop12 hm rfl (BitVec.add_assoc sp 40 8) ?_
  refine End.popStep (base := b) d.x d.pop13 hm rfl (BitVec.add_assoc sp 48 8) ?_
  refine End.popStep (base := b) d.x d.pop14 hm rfl (BitVec.add_assoc sp 56 8) ?_
  refine End.popStep (base := b) d.x d.pop15 hm rfl (BitVec.add_assoc sp 64 8) ?_
  refine End.popStep (base := b) d.x d.pop5 hm rfl (BitVec.add_assoc sp 72 8) ?_
  refine End.retStep (base := b) d.x d.ret hm rfl (BitVec.add_assoc sp 80 8) ?_
  refine ⟨⟨ret,congrArg (· + (8 : W)) input.symm,?_⟩,rfl⟩
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with e|e|e|e|e|e|e <;> subst l
  · exact h3
  · exact h5
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact mx

end Callers.Hinoki.BinaryWeights.Stack
