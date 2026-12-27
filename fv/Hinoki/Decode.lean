import Machine.Segment
import Hinoki.Bytes

namespace Hinoki
open Isa Isa.Core Isa.X86 Machine

/-! Certificates include the effect on flags, including the arbitrary OF written
by the model for SHLD and SAR. No instruction in the block reads a flag. -/

set_option maxHeartbeats 2000000

theorem mov : Machine.decode image 0 = some (regs [(9, .reg 6)], 3) := by decide +kernel

def shldValue := E.or ((E.reg 9).shl 1) ((E.reg 7).shr 63)

theorem shld : Machine.decode image 3 = some (regs
    ([(9, shldValue), (.cf, (E.reg 9).ext 63 1)] ++ zs 64 shldValue) [.of], 5) := by
  decide +kernel

def plus (i j : Nat) : Micro :=
  let a := E.reg i
  let b := E.reg j
  let v := E.add a b
  regs ((i, v) :: addFlags 64 a b (.c 0) v)

theorem pointer : Machine.decode image 8 = some (plus 8 4, 3) := by decide +kernel
theorem double : Machine.decode image 11 = some (plus 7 7, 3) := by decide +kernel

def sign := E.op2 .sar (.reg 6) (.nat 63)

theorem sar : Machine.decode image 14 = some (regs
    ([(6, sign), (.cf, (E.reg 6).ext 62 1)] ++ zs 64 sign) [.of], 4) := by
  decide +kernel

def mask := E.and ((E.reg 6).ext 0 32) (.c 0x87)

theorem reduceMask : Machine.decode image 18 = some (regs
    ((6, mask.ext 0 32) :: logicFlags 32 mask), 6) := by decide +kernel

def combine := E.xor (.reg 6) (.reg 7)

theorem combineLimbs : Machine.decode image 24 = some (regs
    ((6, combine) :: logicFlags 64 combine), 3) := by decide +kernel

def store (offset : W) (src : Loc) : Micro :=
  { acc := some { addr := .add (.reg 8) (.c offset), size := 8, store := [.reg src] } }

theorem high : Machine.decode image 27 = some (store 8 9, 4) := by decide +kernel
theorem low : Machine.decode image 31 = some (store 0 6, 3) := by decide +kernel

end Hinoki
