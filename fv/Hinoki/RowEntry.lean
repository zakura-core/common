import Hinoki.ReduceCall
import Hinoki.InitSetup
import Spec.TraceInitial

/-! Input contract at the inlined build_prover_row operation. The
mask in RDX:RAX and the seed slice are inputs to this fixed-size row. -/
namespace Hinoki.BuildRow
open Isa Isa.Core Machine Caller AccumulateShifted ReduceCall

def entry (base : W) := ReducePrefix.entry base + 0x76
def continuation (base : W) := ReducePrefix.entry base + 438

structure Valid (base target : W) (scratch : Nat) (s : State) : Prop where
  pc : s.rip = entry base
  code : ReducePrefix.image.In (ReducePrefix.entry base) s.mem
  caller : Caller.image.In (site base) s.mem
  kernel : Kernel.image.In base s.mem
  table : Basis.snapshot (basis base) s.mem = Basis.image
  lower : 0x26eca0 ≤ base.toNat
  aligned : base.toNat % 16 = 0
  upper : base.toNat + 0x889c0 + 8 ≤ 2^64
  resolved : s.mem.word (Call.slot base) 8 0 = target
  nonnull : target ≠ 0
  stack : scratch + 2096 ≤ (s.reg 4).toNat
  push : 8 ≤ scratch
  abi : (s.reg 4).toNat % 16 = 0
  locals : (s.reg 4).toNat + 0x120 + 2048 ≤ 2^64
  input : (weights s).toNat + 2048 ≤ 2^64
  slices : (Caller.inputSlices s).toNat + 2048 ≤ 2^64
  sliceAlign : (Caller.inputSlices s).toNat % 16 = 0
  codeStack : Apart base 0x337 (bottom s scratch) (scratch+2096)
  tableStack : Apart (basis base) 2064 (bottom s scratch) (scratch+2096)
  gotStack : Apart (Call.slot base) 8 (bottom s scratch) (scratch+2096)
  weightsStack : Apart (weights s) 2048 (bottom s scratch) (scratch+2096)
  slicesStack : Apart (Caller.inputSlices s) 2048 (bottom s scratch) (scratch+2096)
  codeOut : Apart base 0x337 (values s) 2048
  tableOut : Apart (basis base) 2064 (values s) 2048
  gotOut : Apart (Call.slot base) 8 (values s) 2048
  weightsOut : Apart (weights s) 2048 (values s) 2048
  slicesOut : Apart (Caller.inputSlices s) 2048 (values s) 2048
  seeds : (s.reg 15).toNat + 2048 ≤ 2^64
  seedAlign : (s.reg 15).toNat % 16 = 0
  claim : (s.reg 5).toNat + 56 ≤ 2^64
  claimAlign : (s.reg 5).toNat % 16 = 0
  weightAlign : (weights s).toNat % 16 = 0
  seedsOut : Apart (s.reg 15) 2048 (values s) 2048
  claimOut : Apart (s.reg 5) 56 (values s) 2048
  seedsStack : Apart (s.reg 15) 2048 (bottom s scratch) (scratch+2096)
  claimStack : Apart (s.reg 5) 56 (bottom s scratch) (scratch+2096)

end Hinoki.BuildRow
