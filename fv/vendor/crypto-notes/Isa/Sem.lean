import Isa.Observer
/-! # The meaning of an instruction, with what its observer is shown -/
namespace Isa.Core

/-- The effect of an instruction. -/
def Instr.effect (i : Instr) : Option Micro :=
  match i.mn with
  | .s m => X86.semS m i.ops
  | .v m => X86.semV m i
  | .a x => A64.sem x i.ops
  | .micro μ => some μ

def sem (i : Instr) : Option Micro := (Instr.effect i).map fun μ => { μ with leaks := μ.leaks ++ i.shown μ }

theorem count_set {seen : Array Bool} {i : Nat} (h : seen.getD i true = false) :
    (seen.setIfInBounds i true).count false + 1 = seen.count false := by
  have hi : i < seen.size := by
    refine Nat.lt_of_not_le fun c => ?_
    simp [Array.getD, Nat.not_lt.2 c] at h
  have e : seen[i] = false := by simpa [Array.getD, hi] using h
  have : 0 < seen.count false := Array.count_pos_iff.2 (e ▸ Array.getElem_mem hi)
  rw [Array.setIfInBounds, dite_eq_left hi, Array.count_set hi]
  simp [e]; omega

/-- Marks what jumps, calls and fall-through reach from the places of the list. -/
def reachFrom (code : Array Instr) : List Nat → Array Bool → Array Bool
  | [], seen => seen
  | i :: r, seen =>
    match code[i]?, h : seen.getD i true with
    | some x, false =>
      let to := x.ops.filterMap fun | .label (.code j) => some j | .mem { sym := some (.code j), .. } => some j | _ => none
      let ends := x.mn == .s .ret || x.mn == .s .jmp || x.mn == .s .ud || x.mn == .a .ret || x.mn == .a .b || x.mn == .a .udf
      reachFrom code ((if ends then to else (i + 1) :: to) ++ r) (seen.setIfInBounds i true)
    | _, _ => reachFrom code r seen
termination_by l seen => (seen.count false, l.length)
decreasing_by
  · exact .left _ _ (by have := count_set h; omega)
  · exact .right _ (Nat.lt_succ_self _)

/-- The instruction shows less than the standard observer sees, or jumps where `reachFrom` cannot follow (returns apart). -/
def Instr.exempt (i : Instr) : Bool :=
  i.forPublic || !Observer.standard.all i.sees.contains || (i.mn matches .micro _ | .a (.br ..)) || i.ops.any (· matches .rel _ | .mem { rel := true, .. }) ||
    (i.mn matches .s .jmp | .s .call) && i.ops.any (· matches .r ..)

/-- No instruction that jumps, calls and fall-through reach from the entry is exempt. -/
def Program.forSecrets (p : Program) (entry : Nat) : Bool :=
  let code := p.code.toArray
  (code.zip (reachFrom code [entry] (code.map fun _ => false))).all fun x => !(x.2 && x.1.exempt)

end Isa.Core
