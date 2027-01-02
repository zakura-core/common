import Lean

/-! Use the same module-header parser as the Lean compiler. This checks
direct imports, including multiline headers and nested comments. -/
open Lean

def allowed : List (Name × List Name) := [
  (`Spec, [`BonsaiSpec]),
  (`Machine, [`Isa]),
  (`Kernels, [`Machine, `Isa, `Spec]),
  (`Callers, [`Machine, `Isa, `Spec, `Kernels]),
  (`Artifacts, [`Machine, `Isa, `Spec, `Kernels, `Callers]),
  (`Audit, [`Machine, `Isa, `Spec, `Kernels, `Callers, `Artifacts, `BonsaiSpec])]

def checkModule (file : System.FilePath) (layer : Name) (deps : List Name) : IO Unit := do
  let input := Parser.mkInputContext (← IO.FS.readFile file) file.toString
  let (header, _, messages) ← Parser.parseHeader input
  if messages.hasErrors then throw <| IO.userError s!"Invalid module header in {file}"
  for dep in Elab.HeaderSyntax.imports header do
    unless (layer :: `Init :: `Std :: `Lean :: deps).any (·.isPrefixOf dep.module) do
      throw <| IO.userError s!"{file} cannot import {dep.module} under decision 0000"

def main : IO Unit := do
  for (layer, deps) in allowed do
    let dir : System.FilePath := layer.toString
    for file in ← dir.walkDir do
      if file.extension == some "lean" then checkModule file layer deps
    let root := dir.withExtension "lean"
    if ← root.pathExists then checkModule root layer deps
  IO.println "Checked Lean import direction"
