import Callers.Hinoki.NovelBasis.StartPrefix

/-! A zero logarithm means a one-element output. The compiled routine
stores the weight and returns without reading the basis or calling a kernel. -/
namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

structure BaseCase (I : Image) (b sp p : W) (s : State) : Prop where
  pc : s.rip = b
  stack : s.reg 4 = sp + 120
  log : s.reg 6 = 0
  image : I.In b s.mem
  room : Stack.Room I b sp
  array : SeedRoom I b p
  separate : Apart p 16 sp 144
  len : s.mem.word (sp+136) 8 0 = 1
  ptr : s.mem.word (sp+128) 8 0 = p

variable {I : Image} {b sp p : W} {s : State} {avx : Bool}

private theorem savedArg (r : Stack.Room I b sp) (j : Nat) (lo : 128 ≤ j) (hi : j ≤ 136) :
    (Stack.saves s sp).word (Stack.loc sp j) 8 0 = s.mem.word (Stack.loc sp j) 8 0 := by
  apply Abi.word_congr
  intro k hk _
  apply Stack.saves_outside r.fits
  have := r.fits
  change ¬ Within _ (Stack.loc sp 72) 48
  rw [Within,BitVec.toNat_add (Stack.loc sp j),Stack.atLoc r.fits hi,BitVec.toNat_ofNat,
    Stack.atLoc r.fits (by decide)]
  omega

theorem seed_out {m : Mem} {x y a : W} (fit : p.toNat+16 ≤ 2^64)
    (ha : ¬ Within a p 16) : seed m p x y a = m a := by
  unfold Within at ha
  rw [seed,SliceGuard.write_out,SliceGuard.write_out]
  all_goals (try simp only [Within,BitVec.toNat_add,show (8 : W).toNat = 8 by rfl]) <;> omega

theorem load_seed {p : W} (fit : p.toNat + 16 ≤ 2^64) (m : Mem) (lo hi : W) :
    Single.loadElement (seed m p lo hi) p = hi ++ lo := by
  have high : (seed m p lo hi).word p 16 1 = hi := by
    have highWord (m : Mem) : m.word (p+8) 8 0 = m.word p 16 1 := by
      simp only [Mem.word,Nat.mul_zero,BitVec.add_zero]
      rfl
    rw [← highWord]
    exact Stack.read_same _ _ _
  have low : (seed m p lo hi).word p 16 0 = lo := by
    refine Eq.trans (b := (m.write p 8 [lo]).word p 16 0) ?_ ?_
    · apply Abi.word_congr
      intro j hj _
      apply SliceGuard.write_out
      · rw [BitVec.toNat_add, show (8 : W).toNat = 8 by rfl]; omega
      · simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (8 : W).toNat = 8 by rfl]
        omega
    · exact Stack.read_same _ _ _
  rw [Single.loadElement, high, low]

theorem zero (d : Layout I avx) (h : BaseCase I b sp p s) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 23 u s = some (z,prefixEvents b sp p ++
      End.events b sp (exitAt avx) (Stack.saves s sp)) ∧
      Stack.Restored s z ∧ Single.loadElement z.mem p = s.reg 9 ++ s.reg 8 ∧
      ∀ a, ¬ Within a sp 120 → ¬ Within a p 16 → z.mem a = s.mem a := by
  have size : (Stack.saves s sp).word (sp+136) 8 0 = 1 :=
    (savedArg h.room 136 (by decide) (by decide)).trans h.len
  have out : (Stack.saves s sp).word (sp+128) 8 0 = p :=
    (savedArg h.room 128 (by decide) (by decide)).trans h.ptr
  obtain ⟨t,first,c⟩ := prefixRun d h.room h.array h.image h.pc h.stack
    (by rw [size]; decide) out bmi u
  have pc : t.rip = b + BitVec.ofNat 64 (exitAt avx) := by
    rw [c.pc,ite_eq_left h.log,BitVec.add_assoc]
    cases avx <;> rfl
  obtain ⟨z,last,e⟩ := End.correct d.exit c.image pc bmi (fun i => u (i+15))
  have keep (a : W) (ha : Within a (sp+72) 72) : t.mem a = Stack.saves s sp a := by
    rw [c.mem,seeded]
    apply seed_out h.array.fit
    have sep := h.separate
    have := h.room.fits
    unfold Apart at sep
    change Within _ (Stack.loc sp 72) 72 at ha
    rw [Within,Stack.atLoc h.room.fits (by decide)] at ha
    unfold Within
    omega
  rw [c.stack,Stack.events_eq h.room.fits keep] at last
  refine ⟨z,Scan.append first last,Stack.restore h.room.fits h.stack c.stack c.mx keep e,?_,?_⟩
  · rw [e.mem,c.mem,seeded,load_seed h.array.fit]
  · intro a hs hp
    rw [e.mem,c.mem,seeded,seed_out h.array.fit hp]
    apply Stack.saves_outside h.room.fits
    change ¬ Within _ (Stack.loc sp 72) 48
    rw [Within,Stack.atLoc h.room.fits (by decide)]
    unfold Within at hs
    omega
end Callers.Hinoki.NovelBasis.Start
