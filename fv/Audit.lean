import Lean
import Isa.Example
import BonsaiSpec.Concrete.Blake2
import Machine.Smoke
import Hinoki.ZeroRow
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
      ``Hinoki.Iteration.zero, ``Hinoki.ZeroRow.suffix] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
