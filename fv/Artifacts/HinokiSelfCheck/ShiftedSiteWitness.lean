import Artifacts.HinokiSelfCheck.ShiftedSites
import Artifacts.HinokiSelfCheck.Example

/-! Nonempty inputs at all eight linked PCs. The first eight field elements
occupy 0x10000..0x1007f. A second slice starts immediately after them.
The stack and the BEEP descriptor live outside both slices and the code. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open Isa Isa.Core Machine Callers.Hinoki.ScalarSites Example

private def dataMem : Mem := fun a =>
  if a = ShiftedImages.residue then 0x87 else
  if a = 0x90020 then 8 else
  if a = 0x100a2 then 9 else
  if a = 0x80002 ∨ a = 0x8001a ∨ a = 0x8002a ∨ a = 0x80032 ∨
      a = 0x90002 ∨ a = 0x9001a then 1 else
  if a = 0x800b8 ∨ a = 0x10000 ∨ a = 0x800d0 then 3 else 0

private def regs (b : W) : Loc → W
  | 0 => 16
  | 1 | 6 => 8
  | 2 => 0x10080
  | 3 => if b = beepPclPC then 0x10080 else 0x90000
  | 4 => 0x80000
  | 5 => 8
  | 8 => 0x10080
  | 15 => if b = packingAvxPC ∨ b = beepPclPC then 8 else 0x10080
  | 14 => if b = beepPclPC then 0x90000 else 8
  | 12 | 13 => 0x90000
  | _ => 0

private def sample (c : Site) (b : W) : State :=
  ⟨regs b, place c.image b (place (entry c) (c.target b) dataMem), b⟩

local instance (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

def Possible (c : Site) (b : W) (args : State → Args)
    (extra : State → Prop := fun _ => True) : Prop :=
  ∃ s, s.rip = b ∧ Safe c (args s) s ∧ (args s).src = 0x10000 ∧
    (args s).dst = 0x10080 ∧ (args s).len = 8 ∧ (args s).factor ≠ 0 ∧
    s.reg 0 = s.reg 6 + s.reg 6 ∧ s.reg 14 = s.mem.word (s.reg 3+32) 8 0 ∧ extra s

private theorem feasible (c : Site) (b : W) (args : State → Args)
    {extra : State → Prop} (more : extra (sample c b))
    (blockFit : b.toNat + c.image.bytes.length ≤ 2^64)
    (fit : (c.target b).toNat + (entry c).bytes.length ≤ 2^64)
    (sep : Apart (c.target b) (entry c).bytes.length b c.image.bytes.length)
    (stack : Apart (c.target b) (entry c).bytes.length (0x80000-32) 32)
    (dst : Apart (c.target b) (entry c).bytes.length 0x10080 128)
    (constant : c.avx = true → (sample c b).mem.word (constantPtr c (sample c b)) 8 0 = 0x87)
    (valid : c.avx = true → constantPtr c (sample c b) = ShiftedImages.residue)
    (loadedLen : (sample c b).reg 14 = (sample c b).mem.word ((sample c b).reg 3 + 32) 8 0)
    (results : let q := args (sample c b)
      q.src = 0x10000 ∧ q.dst = 0x10080 ∧ q.len = 8 ∧ q.factor ≠ 0) :
    Possible c b args extra := by
  obtain ⟨src,target,len,scalar⟩ := results
  refine ⟨sample c b,rfl,?_,src,target,len,scalar,rfl,loadedLen,more⟩
  refine ⟨⟨mapped _ _ _ blockFit,?_,loaded _ _ fit sep (mapped _ _ _ fit),
      ⟨fit,stack,?_⟩,constant,?_⟩,?_,?_,?_,?_,?_⟩
  · exact show (32 : Nat) ≤ (0x80000 : W).toNat by decide
  · rw [target,len]; exact dst
  · intro e
    rw [target,len,valid e]
    refine ⟨by decide +kernel,?_,by decide +kernel⟩
    exact show Apart ShiftedImages.residue 8 (0x80000-32) 32 by decide +kernel
  · rw [src,len]; exact ⟨by decide,by decide⟩
  · rw [target,len]; exact ⟨by decide,by decide⟩
  · rw [src,len]; exact show Apart 0x10000 128 (0x80000-32) 32 by decide
  · rw [target,len]; exact show Apart 0x10080 128 (0x80000-32) 32 by decide
  · rw [src,target,len]; decide +kernel

theorem topAvxPossible : Possible topAvx topAvxPC topAvxArgs := by
  apply feasible <;> decide +kernel

theorem packingAvxPossible : Possible packingAvx packingAvxPC packingAvxArgs := by
  apply feasible <;> decide +kernel

theorem beepAvxPossible : Possible beepAvx beepAvxPC beepAvxArgs := by
  apply feasible <;> decide +kernel

theorem splitAvxPossible : Possible splitAvx splitAvxPC splitAvxArgs := by
  apply feasible <;> decide +kernel

theorem topPclPossible : Possible topPcl topPclPC topPclArgs := by
  apply feasible <;> decide +kernel

theorem packingPclPossible : Possible packingPcl packingPclPC packingPclArgs := by
  apply feasible <;> decide +kernel

theorem beepPclPossible :
    Possible beepPcl beepPclPC beepPclArgs (fun s => s.reg 5 = s.reg 15) := by
  apply feasible <;> decide +kernel

theorem splitPclPossible : Possible splitPcl splitPclPC splitPclArgs := by
  apply feasible <;> decide +kernel

end Artifacts.HinokiSelfCheck.ShiftedSites
