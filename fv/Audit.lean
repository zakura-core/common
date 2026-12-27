import Lean
import Isa.Example
import BonsaiSpec.Concrete.Blake2
import Machine.Smoke
import Machine.IndirectTests
import Hinoki.ZeroKernel
import Hinoki.Nonzero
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

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Isa.Example.accepted, ``Isa.Sym.check_sound, ``Isa.Link.valid, ``Isa.Link.stepM_at,
      ``Machine.Smoke.accepted, ``Spec.F128.mulByX_reduce, ``Hinoki.possible, ``Hinoki.mulByX_correct,
      ``Hinoki.update_weight, ``Hinoki.DecoderTests.products, ``Hinoki.DecoderTests.shift,
      ``Hinoki.DecoderTests.counts, ``Hinoki.DecoderTests.boundaries, ``Hinoki.DecoderTests.rejects,
      ``Hinoki.Kernel.layout, ``Hinoki.Kernel.update_bytes, ``Hinoki.Kernel.accumulate_bytes,
      ``Hinoki.Accumulate.possible, ``Hinoki.Accumulate.correct, ``Hinoki.Load.correct,
      ``Hinoki.Branch.correct, ``Hinoki.Advance.correct, ``Hinoki.Iteration.inspect,
      ``Hinoki.Iteration.zero, ``Hinoki.ZeroRow.suffix,
      ``Machine.Indirect.tests, ``Machine.Indirect.readBeforeWrite,
      ``Machine.Indirect.ordinary, ``Machine.Indirect.append, ``Machine.Indirect.lift,
      ``Hinoki.Prologue.correct, ``Hinoki.Call.decode, ``Hinoki.Call.correct, ``Hinoki.Libc.possible,
      ``Hinoki.Libc.compose, ``Hinoki.Copy.source,
      ``Hinoki.Setup.correct, ``Hinoki.StartRow.correct, ``Hinoki.NextRow.correct,
      ``Hinoki.ZeroSlices.row, ``Hinoki.ZeroSlices.suffix, ``Hinoki.Epilogue.correct,
      ``Hinoki.Epilogue.Post.restore, ``Hinoki.ZeroKernel.possible, ``Hinoki.ZeroKernel.correct,
      ``Hinoki.SelectBit.tzcnt, ``Hinoki.SelectBit.ctz_append, ``Hinoki.SelectBit.first, ``Hinoki.SelectBit.selected_eq,
      ``Hinoki.SelectBit.correct, ``Hinoki.ClearBit.decreases, ``Hinoki.ClearBit.bit,
      ``Hinoki.ClearBit.length, ``Hinoki.ClearBit.correct, ``Hinoki.Coordinates.one,
      ``Hinoki.Coordinates.correct, ``Hinoki.Nonzero.correct] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
