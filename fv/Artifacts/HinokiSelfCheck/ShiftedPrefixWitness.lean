import Artifacts.HinokiSelfCheck.ShiftedPrefix
import Artifacts.HinokiSelfCheck.Example

/-! Both outcomes of CMOVB at every linked prefix PC. Swapping 8 and 9
in RDX and RCX keeps the length at 8 but moves the destination by one
field element. The loaded source pointer and the nonzero scalar are fixed. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open Isa Isa.Core Machine Callers.Hinoki.ScalarSites Example

private def prefixMem : Mem := fun a =>
  if a = ShiftedImages.residue then 0x87 else
  if a = 0x80002 ∨ a = 0x80012 ∨ a = 0x8001a ∨ a = 0x80042 then 1 else
  if a = 0x10000 then 3 else 0

private def prefixRegs (x y : W) : Loc → W
  | 1 => y
  | 2 => x
  | 4 => 0x80000
  | 8 => 3
  | _ => 0

private def prefixSample (c : Site) (b x y : W) : State :=
  ⟨prefixRegs x y,place c.image b (place (entry c) (c.target b) prefixMem),b⟩

local instance prefixDecidableApart (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

def PrefixCase (c : Site) (b off x y dst : W) : Prop :=
  ∃ s, s.rip = b ∧ s.reg 2 = x ∧ s.reg 1 = y ∧ Safe c (prefixArgs off s) s ∧
    (prefixArgs off s).src = 0x10000 ∧ (prefixArgs off s).dst = dst ∧
    (prefixArgs off s).len = 8 ∧ (prefixArgs off s).factor ≠ 0

def PrefixPossible (c : Site) (b off : W) : Prop :=
  PrefixCase c b off 8 9 0x10080 ∧ PrefixCase c b off 9 8 0x10090

private theorem feasible (c : Site) (b off x y dst : W)
    (blockFit : b.toNat + c.image.bytes.length ≤ 2^64)
    (fit : (c.target b).toNat + (entry c).bytes.length ≤ 2^64)
    (sep : Apart (c.target b) (entry c).bytes.length b c.image.bytes.length)
    (stack : Apart (c.target b) (entry c).bytes.length (0x80000-32) 32)
    (code : Apart (c.target b) (entry c).bytes.length dst 128)
    (constant : c.avx = true →
      (prefixSample c b x y).mem.word (constantPtr c (prefixSample c b x y)) 8 0 = 0x87)
    (valid : c.avx = true → constantPtr c (prefixSample c b x y) = ShiftedImages.residue)
    (data : Apart ShiftedImages.residue 8 dst 128)
    (room : dst.toNat % 16 = 0 ∧ dst.toNat + 128 ≤ 2^64)
    (output : Apart dst 128 (0x80000-32) 32)
    (buffers : Apart 0x10000 128 dst 128)
    (results : let q := prefixArgs off (prefixSample c b x y)
      q.src = 0x10000 ∧ q.dst = dst ∧ q.len = 8 ∧ q.factor ≠ 0) :
    PrefixCase c b off x y dst := by
  obtain ⟨src,target,len,scalar⟩ := results
  refine ⟨prefixSample c b x y,rfl,rfl,rfl,?_,src,target,len,scalar⟩
  refine ⟨⟨mapped _ _ _ blockFit,?_,loaded _ _ fit sep (mapped _ _ _ fit),
      ⟨fit,stack,?_⟩,constant,?_⟩,?_,?_,?_,?_,?_⟩
  · exact show (32 : Nat) ≤ (0x80000 : W).toNat by decide
  · rw [target,len]; exact code
  · intro e
    rw [target,len,valid e]
    refine ⟨by decide +kernel,?_,data⟩
    exact show Apart ShiftedImages.residue 8 (0x80000-32) 32 by decide +kernel
  · rw [src,len]; exact ⟨by decide,by decide⟩
  · rw [target,len]; exact ⟨room.1,room.2⟩
  · rw [src,len]; exact show Apart 0x10000 128 (0x80000-32) 32 by decide
  · rw [target,len]; exact output
  · rw [src,target,len]; exact buffers

theorem prefixMapAvxPossible : PrefixPossible prefixMapAvx prefixMapAvxPC 0 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixOneAvxPossible : PrefixPossible prefixOneAvx prefixOneAvxPC 0 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixManyAvxPossible : PrefixPossible prefixManyAvx prefixManyAvxPC 16 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixInterAvxPossible : PrefixPossible prefixInterAvx prefixInterAvxPC 0 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixMapPclPossible : PrefixPossible prefixMapPcl prefixMapPclPC 0 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixOnePclPossible : PrefixPossible prefixOnePcl prefixOnePclPC 0 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixManyPclPossible : PrefixPossible prefixManyPcl prefixManyPclPC 24 := by
  constructor <;> apply feasible <;> decide +kernel

theorem prefixInterPclPossible : PrefixPossible prefixInterPcl prefixInterPclPC 64 := by
  constructor <;> apply feasible <;> decide +kernel

end Artifacts.HinokiSelfCheck.ShiftedSites
