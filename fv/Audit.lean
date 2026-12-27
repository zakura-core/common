import Lean
import Isa.Example
import BonsaiSpec.Concrete.Blake2
import Machine.Smoke
import Machine.IndirectTests
import Hinoki.ZeroKernel
import Hinoki.Nonzero
import Hinoki.ScanTests
import Hinoki.Backends
import Hinoki.Family
import Hinoki.PclTests
import Hinoki.ReduceTests
import Hinoki.TargetBit
import Hinoki.MaskDispatch
import Hinoki.DotProduct
import Spec.ProductByX
import Hinoki.DecoderTests

/-! Check the public statement independently of proof elaboration. The ABI here
is a segment boundary, so there is no return-address or stack-pop premise. -/
open Isa Isa.Core Machine Hinoki

example (s : State) (u : Choices) (mapped : image.In s.rip s.mem)
    (fits : image.At (fun _ => True) s.rip)
    (bound : (slot s).toNat + 16 ≤ 2^64)
    (sep : Apart s.rip code.length (slot s) 16) :
    ∃ t, runM X86.fetch .standard 9 u s = some (t, trace s.rip (slot s)) ∧ Post s.rip s t :=
  mulByX_correct s u mapped fits bound sep

/- Keep the call boundary and both exact step counts visible to a reviewer. -/
example (s : State) (base target : W) (scratch : Nat)
    (h : ZeroKernel.Entry base target scratch s)
    (u : Choices) :
    ∃ v c, Indirect.run 11 u s = some (c, ZeroKernel.beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Indirect.run 312332 u' w =
          some (t, ZeroKernel.afterEvents base s w) ∧ ZeroKernel.Result scratch s t :=
  ZeroKernel.correct h u

/- Arbitrary weights, slices, initial output and table contents. -/
example (bmi1 : Bool) (s : State) (base target : W) (scratch : Nat)
    (h : AccumulateShifted.Valid base target scratch s) (u : Choices) :
    ∃ v c, Scan.run bmi1 11 u s = some (c, Entry.beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (AccumulateShifted.body base s).length + 7) u' w =
          some (t, AccumulateShifted.afterEvents base s w) ∧ AccumulateShifted.Result base scratch s t :=
  AccumulateShifted.correct bmi1 h u

/- The release theorem instantiates the table and includes its absolute
trace identity. The entry has no hypothesis about a lazy initializer. -/
example (bmi1 : Bool) (s : State) (base target : W) (scratch : Nat)
    (h : LinkedBasis.Valid base target scratch s) (u : Choices) :
    ∃ v c, Scan.run bmi1 11 u s = some (c, Entry.beforeEvents base target s) ∧
      Prologue.Post s v base ∧ Call.Post base target v c ∧ Libc.Args target scratch c ∧
      (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (AccumulateShifted.body base s).length + 7) u' w =
          some (t, AccumulateShifted.afterEvents base s w) ∧ LinkedBasis.Result base scratch s t :=
  LinkedBasis.correct bmi1 h u

/- Start four instructions earlier in the prover branch of reduce. -/
example (bmi1 : Bool) (s : State) (base target : W) (scratch : Nat)
    (h : ReduceCall.Valid base target scratch s) (u : Choices) :
    ∃ a c, Scan.run bmi1 15 u s =
        some (c, Caller.events base s ++ Entry.beforeEvents base target a) ∧
      Caller.Post base s a ∧ LinkedBasis.Valid base target scratch a ∧
      Libc.Args target scratch c ∧ (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (AccumulateShifted.body base a).length + 7) u' w =
          some (t, AccumulateShifted.afterEvents base a w) ∧ ReduceCall.Result base scratch s t :=
  ReduceCall.correct bmi1 h u

/- Start four instructions earlier in the prover branch of reduce. -/
example (bmi1 : Bool) (s : State) (base target : W) (scratch : Nat)
    (h : Pcl.ReduceCall.Valid base target scratch s) (u : Choices) :
    ∃ a c, Scan.run bmi1 15 u s =
        some (c, Pcl.Caller.events base s ++ Pcl.Entry.beforeEvents base target a) ∧
      Pcl.Caller.Post base s a ∧ Pcl.LinkedBasis.Valid base target scratch a ∧
      Libc.Args target scratch c ∧ (∃ w, Libc.Post scratch c w) ∧
      ∀ w, Libc.Post scratch c w → ∀ u' : Choices,
        ∃ t, Scan.run bmi1 (5 + (Pcl.AccumulateShifted.body base a).length + 7) u' w =
          some (t, Pcl.AccumulateShifted.afterEvents base a w) ∧ Pcl.ReduceCall.Result base scratch s t :=
  Pcl.ReduceCall.correct bmi1 h u

/- Keep both CPU interpretations in the audited interface. The event list
and postcondition are independent of the CPU mode and undefined choices. -/
example (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (safe : Coordinates.Safe base s) (pc : s.rip = base+0x120)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (code : Apart base 372 (s.reg 4) 2048)
    (sep : Apart (s.reg 4) 2048 (s.reg 14) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 8 = BitVec.ofNat 64 (16 * i.val))
    (loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i)
    (mask : ClearBit.coordinate s = s.reg 6 ++ s.reg 7)
    (nz : weight s.mem (s.reg 4) i ≠ 0) :
    ∃ t, Scan.run bmi1 (Nonzero.events base s i).length u s =
      some (t, Nonzero.events base s i) ∧ Nonzero.Post base s t i :=
  Nonzero.correct bmi1 s u base i safe pc stack code sep idx scaled loaded mask nz

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Isa.Example.accepted, ``Isa.Sym.check_sound, ``Isa.Link.valid, ``Isa.Link.stepM_at,
      ``Machine.Smoke.accepted, ``Spec.F128.mulByX_reduce, ``Hinoki.possible, ``Hinoki.mulByX_correct,
      ``Hinoki.update_weight, ``Hinoki.DecoderTests.products, ``Hinoki.DecoderTests.shift,
      ``Hinoki.DecoderTests.counts, ``Hinoki.DecoderTests.boundaries, ``Hinoki.DecoderTests.rejects,
      ``Spec.F128.dot_congr, ``Hinoki.DotProduct.narrow_correct, ``Hinoki.DotProduct.wide_correct,
      ``Hinoki.MaskDispatch.avx2, ``Hinoki.MaskDispatch.pclmul,
      ``Hinoki.DotSetup.correct, ``Hinoki.DotSetup.init_eq,
      ``Hinoki.AddPairs128.layout, ``Hinoki.AddPairs256.layout, ``Hinoki.DotHelperCall.correct,
      ``Hinoki.DotDispatch.avx2, ``Hinoki.DotDispatch.pclmul,
      ``Hinoki.DotDispatch.helper128, ``Hinoki.DotDispatch.helper256,
      ``Hinoki.DotGuard.mask_avx2, ``Hinoki.DotGuard.mask_pclmul,
      ``Hinoki.DotGuard.avx2_possible, ``Hinoki.DotGuard.pclmul_possible,
      ``Hinoki.Dot.layout, ``Hinoki.Pcl.Dot.layout, ``Hinoki.DotCall.avx2, ``Hinoki.DotCall.pclmul,
      ``Hinoki.ReducePrefix.layout, ``Hinoki.ReducePrefix.adjacent,
      ``Hinoki.Pcl.ReducePrefix.layout, ``Hinoki.Pcl.ReducePrefix.adjacent,
      ``Spec.TracePacking.rho_trace, ``Hinoki.TargetBit.mask,
      ``Hinoki.TargetBit.correct, ``Hinoki.TargetBit.initial_value,
      ``Hinoki.ReduceTests.clears, ``Hinoki.ReduceTests.products, ``Hinoki.ReduceTests.selection,
      ``Hinoki.ReduceTests.boundaries, ``Hinoki.ReduceTests.rejects,
      ``Hinoki.PclTests.moves, ``Hinoki.PclTests.products, ``Hinoki.PclTests.shift,
      ``Hinoki.PclTests.padding, ``Hinoki.PclTests.boundaries, ``Hinoki.PclTests.rejects,
      ``Hinoki.Pcl.Kernel.layout, ``Hinoki.Pcl.Kernel.update_bytes, ``Hinoki.Pcl.Kernel.accumulate_bytes,
      ``Hinoki.Pcl.Setup.correct, ``Hinoki.Pcl.StartRow.correct, ``Hinoki.Pcl.Call.correct,
      ``Hinoki.Pcl.Entry.correct, ``Hinoki.Pcl.Accumulate.correct, ``Hinoki.Pcl.Nonzero.correct,
      ``Hinoki.Pcl.Product.correct, ``Hinoki.Pcl.ProductExit.correct, ``Hinoki.Pcl.Slices.correct,
      ``Hinoki.Pcl.AccumulateShifted.correct, ``Hinoki.Pcl.LinkedBasis.trace,
      ``Hinoki.Pcl.LinkedBasis.correct, ``Hinoki.Pcl.Caller.correct, ``Hinoki.Pcl.ReduceCall.enter,
      ``Hinoki.Pcl.ReduceCall.possible, ``Hinoki.Pcl.ReduceCall.correct, ``Hinoki.Backends.agree,
      ``Hinoki.BuildRow.ready, ``Hinoki.BuildRow.correct, ``Hinoki.BuildRow.possible,
      ``Hinoki.Pcl.BuildRow.ready, ``Hinoki.Pcl.BuildRow.correct, ``Hinoki.Pcl.BuildRow.possible,
      ``Hinoki.Family.correct, ``Hinoki.Family.agree, ``Hinoki.Family.possible,
      ``Hinoki.Kernel.layout, ``Hinoki.Kernel.update_bytes, ``Hinoki.Kernel.accumulate_bytes,
      ``Hinoki.Accumulate.possible, ``Hinoki.Accumulate.correct, ``Hinoki.Load.correct,
      ``Hinoki.Branch.correct, ``Hinoki.Advance.correct, ``Hinoki.Iteration.inspect,
      ``Hinoki.Iteration.zero, ``Hinoki.ZeroRow.suffix,
      ``Machine.Indirect.tests, ``Machine.Indirect.readBeforeWrite,
      ``Machine.Indirect.ordinary, ``Machine.Indirect.append, ``Machine.Indirect.lift,
      ``Hinoki.Prologue.correct, ``Hinoki.Call.decode, ``Hinoki.Call.correct, ``Hinoki.Libc.possible,
      ``Hinoki.CopyReturn.compose, ``Hinoki.Copy.source,
      ``Hinoki.Setup.correct, ``Hinoki.StartRow.correct, ``Hinoki.NextRow.correct,
      ``Hinoki.ZeroSlices.row, ``Hinoki.ZeroSlices.suffix, ``Hinoki.Epilogue.correct,
      ``Hinoki.Epilogue.Post.restore, ``Hinoki.ZeroKernel.possible, ``Hinoki.ZeroKernel.correct,
      ``Machine.Scan.native, ``Machine.Scan.append, ``Machine.Scan.lift,
      ``Hinoki.ScanTests.flags, ``Hinoki.ScanTests.offsets,
      ``Hinoki.Ordinary.accumulate, ``Hinoki.Ordinary.clear, ``Hinoki.Ordinary.advance,
      ``Hinoki.SelectBit.tzcnt, ``Hinoki.SelectBit.ctz_append, ``Hinoki.SelectBit.first, ``Hinoki.SelectBit.selected_eq,
      ``Hinoki.SelectBit.correct, ``Hinoki.ClearBit.decreases, ``Hinoki.ClearBit.bit,
      ``Hinoki.ClearBit.length, ``Hinoki.ClearBit.correct, ``Hinoki.Coordinates.one,
      ``Hinoki.Coordinates.correct, ``Hinoki.Nonzero.correct,
      ``Spec.F128.degree, ``Spec.F128.vectors, ``Spec.F128.mul_two, ``Hinoki.Carryless.polynomial_eq,
      ``Hinoki.Carryless.low, ``Hinoki.Carryless.high, ``Hinoki.Carryless.crossLow, ``Hinoki.Carryless.crossHigh,
      ``Hinoki.ProductStart.correct, ``Hinoki.ProductMiddle.correct, ``Hinoki.ProductEnd.correct,
      ``Hinoki.Product.correct, ``Hinoki.ProductExit.correct, ``Hinoki.FromProduct.correct,
      ``Hinoki.Contribution.correct, ``Hinoki.InspectScan.inspect, ``Hinoki.InspectScan.zero,
      ``Hinoki.Lane.correct, ``Hinoki.Visit.correct, ``Hinoki.Slices.correct, ``Hinoki.Entry.correct,
      ``Spec.Basis.trace_correct, ``Spec.Basis.absolute_eq, ``Spec.Basis.duality,
      ``Hinoki.Basis.mapped_iff, ``Hinoki.Basis.read, ``Hinoki.Basis.view_eq, ``Hinoki.Basis.mask_eq,
      ``Hinoki.LinkedBasis.coordinates, ``Hinoki.LinkedBasis.trace,
      ``Hinoki.LinkedBasis.correct, ``Hinoki.Caller.correct, ``Hinoki.ReduceCall.enter,
      ``Hinoki.ReduceCall.possible, ``Hinoki.ReduceCall.correct,
      ``Hinoki.AccumulateShifted.correct, ``Hinoki.AccumulateShifted.possible,
      ``Hinoki.OuterScan.setup, ``Hinoki.OuterScan.start, ``Hinoki.OuterScan.next, ``Hinoki.OuterScan.exit] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
