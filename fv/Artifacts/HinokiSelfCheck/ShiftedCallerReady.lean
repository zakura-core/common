import Callers.Hinoki.NovelBasis.StartZero
import Artifacts.HinokiSelfCheck.ShiftedNovelReady
import Callers.Hinoki.NovelBasis.StartInit
import Callers.Hinoki.NovelBasis.StackRestore

/-! Entry conditions at the System V boundary. Only the original memory
must contain the code, tables, slice descriptor and reduction constant.
The memory at the loop head is computed by the prologue stores. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.NovelBasis
open Callers.Hinoki.NovelBasis.Linked

def callerTables (q : Config) : Start.Tables :=
  ⟨q.inv, q.norm, BitVec.ofNat 64 q.ilen, BitVec.ofNat 64 q.nlen⟩

def callerMem (q : Config) (s : State) :=
  Start.initMem (Start.metaMem (Start.seed (Stack.saves s q.sp) q.p (s.reg 8) (s.reg 9))
    q.sp (callerTables q) q.avx) q.sp

structure CallerReady (q : Config) (s : State) : Prop where
  pc : s.rip = q.base
  stack : s.reg 4 = q.sp + 120
  log : s.reg 6 = BitVec.ofNat 64 q.log
  point : s.reg 1 ++ s.reg 2 = q.point
  mx : s.reg Loc.mxcsr = q.mxcsr
  lenStack : s.mem.word (q.sp+136) 8 0 = BitVec.ofNat 64 q.cap
  outStack : s.mem.word (q.sp+128) 8 0 = q.p
  reads : Start.Reads (callerTables q) s.mem (s.reg 7)
  objFit : (s.reg 7).toNat + 32 ≤ 2^64
  objStack : Apart (s.reg 7) 32 q.sp 120
  objArray : Apart (s.reg 7) 32 q.p (16*q.cap)
  positive : 0 < q.log
  small : q.log < 63
  il : q.log ≤ q.ilen
  nl : q.log ≤ q.nlen
  ib : q.ilen < 2^64
  nb : q.nlen < 2^64
  low : 32 ≤ q.sp.toNat
  high : q.sp.toNat + 144 ≤ 2^64
  align : q.sp.toNat % 16 = 0
  array : Pcl.BufferOk q.p q.cap
  inverses : Pcl.BufferOk q.inv q.log
  normalizers : Pcl.BufferOk q.norm q.log
  stackArray : Apart q.p (16*q.cap) (q.sp-32) 176
  invStack : Apart q.inv (16*q.log) (q.sp-32) 152
  normStack : Apart q.norm (16*q.log) (q.sp-32) 152
  invArray : Apart q.inv (16*q.log) q.p (16*q.cap)
  normArray : Apart q.norm (16*q.log) q.p (16*q.cap)
  image : (novelImage q).In q.base s.mem
  code : q.base.toNat + (novelImage q).bytes.length ≤ 2^64
  codeStack : Apart q.base (novelImage q).bytes.length (q.sp-32) 152
  codeArray : Apart q.base (novelImage q).bytes.length q.p (16*q.cap)
  avx : q.avx = true → AvxArray (novelTarget q) q.p (q.sp-8) q.cap s.mem
  pcl : q.avx = false → ArrayReady pclmul (novelTarget q) q.p (q.sp-8) q.cap s.mem
  callee : Apart (novelTarget q) (if q.avx then avx2 else pclmul).bytes.length (q.sp-32) 152
  constant : q.avx = true → Apart (ShiftedAvx.residuePtr (novelTarget q)) 8 (q.sp-32) 152
  initial : q.initial = callerMem q s

namespace CallerReady
variable {q : Config} {s : State} (h : CallerReady q s)
include h

private theorem below : (q.sp-32).toNat + 32 = q.sp.toNat := by
  have := h.low
  rw [BitVec.toNat_sub, show (32 : W).toNat = 32 by rfl]; omega

theorem room : Stack.Room (novelImage q) q.base q.sp := by
  have := h.below
  have sep := h.codeStack
  refine ⟨h.code,h.high,?_⟩
  unfold Apart at *
  omega

theorem seedRoom : Start.SeedRoom (novelImage q) q.base q.p := by
  have sep := h.codeArray
  have pos : 0 < q.cap := Nat.two_pow_pos _
  have := h.array.fits
  refine ⟨h.code,by omega,?_⟩
  unfold Apart at *
  omega

private theorem savedSlot (i : Nat) (lo : 120 ≤ i) (hi : i ≤ 136) :
    (Stack.saves s q.sp).word (Stack.loc q.sp i) 8 0 = s.mem.word (Stack.loc q.sp i) 8 0 := by
  apply Abi.word_congr
  intro k hk _
  apply Stack.saves_outside h.high
  change ¬ Within _ (Stack.loc q.sp 72) 48
  have := h.high
  rw [Within, BitVec.toNat_add (Stack.loc q.sp i), Stack.atLoc h.high hi,
    Stack.atLoc h.high (by decide), BitVec.toNat_ofNat]
  omega

theorem savedLen :
    (Stack.saves s q.sp).word (q.sp+136) 8 0 = BitVec.ofNat 64 q.cap :=
  (h.savedSlot 136 (by decide) (by decide)).trans h.lenStack

theorem savedOut : (Stack.saves s q.sp).word (q.sp+128) 8 0 = q.p :=
  (h.savedSlot 128 (by decide) (by decide)).trans h.outStack

theorem seedReads : Start.Reads (callerTables q)
    (Start.seed (Stack.saves s q.sp) q.p (s.reg 8) (s.reg 9)) (s.reg 7) := by
  have pos : 0 < q.cap := Nat.two_pow_pos _
  have sep := h.objStack
  have arr := h.objArray
  have fit := h.seedRoom.fit
  unfold Apart at sep arr
  have saved (i : Nat) (hi : i ≤ 112) {m : Mem}
      (r : Start.Reads (callerTables q) m (s.reg 7)) (x : W) :
      Start.Reads (callerTables q) (Stack.write m q.sp i x) (s.reg 7) := by
    apply r.write h.objFit
    · have := h.high; rw [Stack.atLoc h.high (by omega)]; omega
    · rw [Apart, Stack.atLoc h.high (by omega)]; omega
  have r : Start.Reads (callerTables q) (Stack.saves s q.sp) (s.reg 7) := by
    unfold Stack.saves
    repeat' apply saved _ (by decide)
    exact h.reads
  apply Start.Reads.write _ h.objFit _ _ (s.reg 9)
  · apply r.write h.objFit (by omega) (by unfold Apart; omega)
  · rw [BitVec.toNat_add,show (8 : W).toNat = 8 by rfl]; omega
  · rw [Apart,BitVec.toNat_add,show (8 : W).toNat = 8 by rfl]; omega


omit h in
private theorem seed_outside {p : W} (fit : p.toNat + 16 ≤ 2^64)
    (m : Mem) (lo hi a : W) (out : ¬ Within a p 16) :
    Start.seed m p lo hi a = m a := by
  unfold Within at out
  unfold Start.seed
  refine (SliceGuard.write_out _ _ _ _ ?_ ?_).trans (SliceGuard.write_out _ _ _ _ (by omega) ?_)
  · rw [BitVec.toNat_add, show (8 : W).toNat = 8 by rfl]; omega
  · rw [Within, BitVec.toNat_add, show (8 : W).toNat = 8 by rfl]; omega
  · unfold Within; omega

private theorem init_outside (m : Mem) (a : W) (out : ¬ Within a (q.sp+16) 16) :
    Start.initMem m q.sp a = m a := by
  have fit : (q.sp+16).toNat + 16 ≤ 2^64 := by
    change (Stack.loc q.sp 16).toNat + 16 ≤ 2^64
    have := h.high
    rw [Stack.atLoc h.high (by decide)]; omega
  exact Single.store_out m (q.sp+16) (0#64 ++ 0x87#64) a fit out

private theorem initial_outside (a : W) (out : ¬ Within a q.sp 32) :
    q.initial a = Start.seed (Stack.saves s q.sp) q.p (s.reg 8) (s.reg 9) a := by
  have fits := h.high
  unfold Within at out
  rw [h.initial,callerMem,h.init_outside]
  · unfold Start.metaMem
    split <;> repeat' rw [Stack.outside h.high (by decide) _ (by omega)]
  · change ¬ Within a (Stack.loc q.sp 16) 16
    rw [Within,Stack.atLoc h.high (by decide)]
    omega

private theorem unchanged (a : W) (out : ¬ Within a q.sp 32)
    (dst : ¬ Within a q.p (16*q.cap)) : q.initial a = Stack.saves s q.sp a := by
  have pos : 0 < q.cap := Nat.two_pow_pos _
  rw [h.initial_outside a out, seed_outside h.seedRoom.fit]
  unfold Within at dst ⊢
  omega

theorem frame (a : W) (stack : ¬ Within a (q.sp-32) 152)
    (array : ¬ Within a q.p (16*q.cap)) : q.initial a = s.mem a := by
  have := h.below
  unfold Within at stack
  refine (h.unchanged a (by unfold Within; omega) array).trans (Stack.saves_outside h.high a ?_)
  change ¬ Within _ (Stack.loc q.sp 72) 48
  rw [Within,Stack.atLoc h.high (by decide)]
  omega

theorem keep (a : W) (inside : Within a (q.sp+72) 72) : q.initial a = Stack.saves s q.sp a := by
  have := h.below
  have sep := h.stackArray
  unfold Apart at sep
  change Within a (Stack.loc q.sp 72) 72 at inside
  rw [Within, Stack.atLoc h.high (by decide)] at inside
  apply h.unchanged <;> unfold Within <;> omega

theorem weight : q.weight = s.reg 9 ++ s.reg 8 := by
  have := h.below
  have sep := h.stackArray
  unfold Apart at sep
  have pos : 0 < q.cap := Nat.two_pow_pos _
  refine Eq.trans ?_ (Start.load_seed h.seedRoom.fit (Stack.saves s q.sp) _ _)
  apply Pcl.load_eq h.seedRoom.fit
  intro a inside
  apply h.initial_outside
  unfold Within at inside ⊢
  omega

private theorem table {p : W} (ok : Pcl.BufferOk p q.log)
    (st : Apart p (16*q.log) (q.sp-32) 152) (arr : Apart p (16*q.log) q.p (16*q.cap))
    {i : Nat} (lt : i < q.log) :
    Single.loadElement q.initial (Pcl.ptr p i) = Single.loadElement s.mem (Pcl.ptr p i) := by
  apply Pcl.load_eq (ok.limit lt)
  intro a ha
  have inside := ok.inside lt ha
  unfold Apart at st arr
  unfold Within at inside
  apply h.frame <;> unfold Within <;> omega

theorem inverse {i : Nat} (lt : i < q.log) :
    q.inverse i = Single.loadElement s.mem (Pcl.ptr q.inv i) :=
  h.table h.inverses h.invStack h.invArray lt

theorem normalizer {i : Nat} (lt : i < q.log) :
    q.normalizer i = Single.loadElement s.mem (Pcl.ptr q.norm i) :=
  h.table h.normalizers h.normStack h.normArray lt


private theorem mapped {I : Image} {p : W} (image : I.In p s.mem)
    (fit : p.toNat + I.bytes.length ≤ 2^64)
    (st : Apart p I.bytes.length (q.sp-32) 152)
    (arr : Apart p I.bytes.length q.p (16*q.cap)) : I.In p q.initial := by
  intro k x hx
  have := (List.getElem?_eq_some_iff.mp hx).1
  unfold Apart at st arr
  refine (h.frame _ ?_ ?_).trans (image k x hx)
  all_goals rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat]; omega

private theorem arrayReady {I : Image}
    (inCode : ArrayReady I (novelTarget q) q.p (q.sp-8) q.cap s.mem)
    (st : Apart (novelTarget q) I.bytes.length (q.sp-32) 152) :
    ArrayReady I (novelTarget q) q.p (q.sp-8) q.cap q.initial :=
  { inCode with image := h.mapped inCode.image inCode.room.fits st inCode.code }

private theorem avxReady (mode : q.avx = true) :
    AvxArray (novelTarget q) q.p (q.sp-8) q.cap q.initial := by
  have av := h.avx mode
  have st := h.callee
  rw [ite_eq_left mode] at st
  refine ⟨h.arrayReady av.toArrayReady st,
    ?_,av.fits,av.stable,av.readonly⟩
  refine Eq.trans ?_ av.constant
  apply Abi.word_congr
  intro k hk _
  have fit := av.fits
  have arr := av.readonly
  have sep := h.constant mode
  unfold Apart at sep arr
  apply h.frame <;> rw [Within,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

private theorem pclReady (mode : q.avx = false) :
    ArrayReady pclmul (novelTarget q) q.p (q.sp-8) q.cap q.initial := by
  apply h.arrayReady (h.pcl mode)
  simpa only [mode,Bool.false_eq_true,ite_false] using h.callee

private theorem oldSlot (i : Nat) (lo : 120 ≤ i) (hi : i ≤ 136) :
    q.initial.word (Stack.loc q.sp i) 8 0 = s.mem.word (Stack.loc q.sp i) 8 0 := by
  refine Eq.trans ?_ (h.savedSlot i lo hi)
  apply Abi.word_congr
  intro k hk _
  apply h.keep
  change Within _ (Stack.loc q.sp 72) 72
  have := h.high
  rw [Within, BitVec.toNat_add (Stack.loc q.sp i), Stack.atLoc h.high hi,
    Stack.atLoc h.high (by omega), BitVec.toNat_ofNat]
  omega

private theorem metaSlot (i : Nat) (hi : i ≤ 8) :
    q.initial.word (Stack.loc q.sp i) 8 0 =
    (Start.metaMem (Start.seed (Stack.saves s q.sp) q.p (s.reg 8) (s.reg 9))
      q.sp (callerTables q) q.avx).word (Stack.loc q.sp i) 8 0 := by
  rw [h.initial,callerMem]
  apply Abi.word_congr
  intro k hk _
  apply h.init_outside
  change ¬ Within _ (Stack.loc q.sp 16) 16
  have := h.high
  rw [Within, BitVec.toNat_add (Stack.loc q.sp i), Stack.atLoc h.high (by omega),
    Stack.atLoc h.high (by omega), BitVec.toNat_ofNat]
  omega

private theorem metadata :
    q.initial.word (q.sp+(if q.avx then 8 else 0)) 8 0 = BitVec.ofNat 64 q.ilen ∧
    (q.avx = true → q.initial.word q.sp 8 0 = BitVec.ofNat 64 q.nlen) ∧
    (q.avx = false → q.initial.word (q.sp+8) 8 0 = q.inv) := by
  have z := h.metaSlot 0 (by decide)
  have e := h.metaSlot 8 (by decide)
  cases mode : q.avx
  · simp only [mode, Start.metaMem, Bool.false_eq_true, ite_false] at z e
    rw [Stack.read_other h.high (by decide) (by decide) (by decide)] at z
    exact ⟨z.trans (Stack.read_same _ _ _), by simp, fun _ => e.trans (Stack.read_same _ _ _)⟩
  · simp only [mode, Start.metaMem, ite_true] at z e
    rw [Stack.read_other h.high (by decide) (by decide) (by decide)] at e
    refine ⟨e.trans (Stack.read_same _ _ _),fun _ => ?_,by simp⟩
    have count : q.initial.word (Stack.loc q.sp 0) 8 0 = BitVec.ofNat 64 q.nlen :=
      z.trans (Stack.read_same _ _ _)
    rwa [show Stack.loc q.sp 0 = q.sp from BitVec.add_zero _] at count

private theorem residue : q.initial.word (q.sp+16) 16 0 = 0x87 := by
  rw [h.initial,callerMem]
  generalize Start.metaMem _ _ _ _ = m
  have saved := Single.load_store m (q.sp+16) (0#64 ++ 0x87#64)
  simp only [Single.loadElement,Single.storeElement,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right] at saved
  have e :=
    congrArg (fun x => x.extractLsb' 0 64) saved
  simp only [BitVec.extractLsb'_append_eq_right] at e
  exact e

omit h in
private theorem smaller {p b : W} {n : Nat} (sep : Apart p n b 152) :
    Apart p n b 96 := by unfold Apart at *; omega

theorem ready : NovelReady q := by
  obtain ⟨invCount,normCount,invPtr⟩ := h.metadata
  exact ⟨⟨h.positive,h.small,h.il,h.nl,h.ib,h.nb,h.low,h.high,h.align,h.array,
    h.inverses,h.normalizers,h.stackArray,smaller h.invStack,smaller h.normStack,
    h.invArray,h.normArray,h.mapped h.image h.code h.codeStack h.codeArray,
    h.code,smaller h.codeStack,h.codeArray,
    (h.oldSlot 136 (by decide) (by decide)).trans h.lenStack,
    (h.oldSlot 128 (by decide) (by decide)).trans h.outStack,
    invCount,normCount,invPtr,h.residue⟩,h.avxReady,h.pclReady,smaller h.callee,
    fun mode => smaller (h.constant mode)⟩

end CallerReady
end Artifacts.HinokiSelfCheck.Shifted
