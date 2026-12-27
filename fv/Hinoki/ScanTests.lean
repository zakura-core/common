import Hinoki.SelectBit

/-! Execute the actual register scans and the selection sequence from
the linked kernel. Check results, flags and next PC independently of the
symbolic proof, including a zero source whose BSF result is arbitrary. -/
namespace Hinoki.ScanTests
open Isa Isa.Core Machine

private def start (lo hi : W) : State :=
  ⟨fun r => if r = 11 then lo else if r = 15 then hi else 0,
   fun a => Kernel.code[a.toNat]?.getD 0, 0x120⟩

private def choices : Choices :=
  fun _ r => if r = 12 then 0xdeadbeef else if r = 13 then 0xffffffffffffffff
    else if r = Loc.sf then 0 else 1

private def first (bmi1 : Bool) (x : W) := do
  let (s, es) ← Scan.run bmi1 1 choices (start x 0)
  return ([s.reg 12, s.reg .cf, s.reg .zf, s.reg .sf, s.reg .of, s.rip], es)

private def offset (bmi1 : Bool) (lo hi : W) := do
  let (s, es) ← Scan.run bmi1 6 choices (start lo hi)
  return (s.reg 13, s.rip, es)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem flags :
    first false 0 = some ([0xdeadbeef, 1, 1, 0, 1, 0x125], [quiet 0x120]) ∧
    first true 0 = some ([64, 1, 0, 0, 1, 0x125], [quiet 0x120]) ∧
    first false 1 = some ([0, 1, 0, 0, 1, 0x125], [quiet 0x120]) ∧
    first true 1 = some ([0, 0, 1, 0, 1, 0x125], [quiet 0x120]) := by decide +kernel

/-- Bit 70 tests a discarded low scan. Bit 3 tests a discarded high scan
whose unspecified value wraps when 64 is added. Bit 127 tests the last slot. -/
theorem offsets : ∀ bmi1 : Bool,
    offset bmi1 0 64 = some (1120, 0x139, SelectBit.events 0) ∧
    offset bmi1 8 0 = some (48, 0x139, SelectBit.events 0) ∧
    offset bmi1 0 (1 <<< 63) = some (2032, 0x139, SelectBit.events 0) ∧
    offset bmi1 (1 <<< 63) 1 = some (1008, 0x139, SelectBit.events 0) := by decide +kernel

end Hinoki.ScanTests
