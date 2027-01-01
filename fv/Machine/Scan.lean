import Machine.Indirect

/-! Interpret the leading F3 [REX.W] 0F BC register forms
according to BMI1 availability. Other instructions use the existing model. -/
namespace Machine.Scan
open Isa Isa.Core

def Plain (I : Image) (base : W) (e : Event) : Prop :=
  (∃ k b, e.rip = base + BitVec.ofNat 64 k ∧ I.bytes[k]? = some b ∧ b ≠ 0xf3) ∧
    Link.Misses I base e

/-- BSF leaves its destination unspecified for zero. The model tracks
ZF, CF, SF and OF. Of these, BSF specifies only ZF. -/
def bsf (s : State) (u : Loc → W) (nx : W) (d r : Loc) : State :=
  let x := s.reg r
  let writes := [(d, if x = 0 then u d else x.ctz), (Loc.zf, W.ofBool (decide (x = 0))),
    (Loc.cf, u .cf), (Loc.sf, u .sf), (Loc.of, u .of)]
  ⟨setAll s.reg writes, s.mem, nx⟩

/-- The 32-bit form reads only the low dword. A nonzero input yields
a count below 32, already zero-extended to a full register. On zero
input leave the full destination unconstrained. -/
def bsf32 (s : State) (u : Loc → W) (nx : W) (d r : Loc) : State :=
  let x := W.ext (s.reg r) 0 32
  let writes := [(d, if x = 0 then u d else x.ctz), (Loc.zf, W.ofBool (decide (x = 0))),
    (Loc.cf, u .cf), (Loc.sf, u .sf), (Loc.of, u .of)]
  ⟨setAll s.reg writes, s.mem, nx⟩

def legacy (i : Instr) : Option (Loc × Loc) :=
  match i.mn, i.ops with
  | .s .tzcnt, [.r d 64, .r r 64] => some (d,r)
  | .s .tzcnt, [.r d 32, .r r 32] => some (d,r)
  | _, _ => none

/-- Use the existing decoder for lengths and operands in both modes.
Restrict the override to the supported F3-leading register form. -/
def step (bmi1 : Bool) (u : Loc → W) (s : State) : Option (State × List Event) :=
  if bmi1 = false ∧ s.mem s.rip = 0xf3 then
    match (X86.fetch s.mem).code s.rip with
    | some (i,nx) =>
      match legacy i with
      | some (d,r) =>
        let scan := match i.ops with
          | [.r _ 32, .r _ 32] => bsf32
          | _ => bsf
        some (scan s u nx d r, [quiet s.rip])
      | none => Indirect.step u s
    | none => Indirect.step u s
  else Indirect.step u s

def run (bmi1 : Bool) : Nat → Choices → State → Option (State × List Event)
  | 0, _, s => some (s, [])
  | n+1, u, s => do
    let (t, es) ← step bmi1 (u 0) s
    let (v, rest) ← run bmi1 n (fun j => u (j+1)) t
    return (v, es ++ rest)

def Runs (bmi1 : Bool) (s : State) (u : Choices) (events : List Event)
    (post : State → Prop) : Prop :=
  ∃ t, run bmi1 events.length u s = some (t, events) ∧ post t

variable {bmi1 : Bool} {s t v : State} {u : Choices} {n k : Nat} {es rest : List Event}

theorem native (n : Nat) (u : Choices) (s : State) :
    run true n u s = Indirect.run n u s := by
  induction n generalizing u s with
  | zero => rfl
  | succ n ih =>
    rw [run, Indirect.run]
    simp only [step, Bool.true_eq_false, false_and, ite_false, ih]

theorem cons (a : step bmi1 (u 0) s = some (t,es))
    (b : run bmi1 n (fun j => u (j+1)) t = some (v,rest)) :
    run bmi1 (n+1) u s = some (v,es ++ rest) := by
  rw [run, a]
  simp only [bind, Option.bind, b, pure]

theorem append (a : run bmi1 n u s = some (t,es))
    (b : run bmi1 k (fun j => u (j+n)) t = some (v,rest)) :
    run bmi1 (n+k) u s = some (v,es ++ rest) := by
  induction n generalizing s u es with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at a
    obtain ⟨rfl,rfl⟩ := a
    rw [Nat.zero_add]; exact b
  | succ n ih =>
    rw [run] at a
    cases hs : step bmi1 (u 0) s with
    | none => simp [hs] at a
    | some x =>
      obtain ⟨c,front⟩ := x
      cases hr : run bmi1 n (fun j => u (j+1)) c with
      | none => simp [hs,hr] at a
      | some y =>
        obtain ⟨d,ys⟩ := y
        simp only [hs, hr, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at a
        obtain ⟨rfl,rfl⟩ := a
        rw [Nat.succ_add, List.append_assoc]
        exact cons hs (ih hr (by simpa only [Nat.add_assoc, Nat.add_comm 1] using b))

private theorem preserved {I : Image} {base : W} {e : Event}
    (m : I.In base s.mem) (h : stepM X86.fetch .standard (u 0) s = some (t,e))
    (q : Link.Misses I base e) : I.In base t.mem := by
  unfold stepM Core.step at h
  split at h
  · cases h
  split at h
  · cases h
  exact Link.in_step m h q

/-- Reuse an ordinary execution only after proving that the fetched first
byte at every executed PC is outside the override, even after stores. -/
theorem lift (bmi1 : Bool) {I : Image} {base : W} (m : I.In base s.mem)
    (h : runM X86.fetch .standard n u s = some (t,es))
    (plain : ∀ e ∈ es, Plain I base e) : run bmi1 n u s = some (t,es) := by
  induction n generalizing s u es with
  | zero => exact h
  | succ n ih =>
    rw [runM] at h
    cases hs : stepM X86.fetch .standard (u 0) s with
    | none => simp [hs] at h
    | some x =>
      obtain ⟨a,e⟩ := x
      cases hr : runM X86.fetch .standard n (fun j => u (j+1)) a with
      | none => simp [hs,hr] at h
      | some y =>
        obtain ⟨b,ys⟩ := y
        simp only [hs, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨⟨i,byte,pc,hb,ne⟩,miss⟩ := plain e (by simp)
        have safe : s.mem s.rip ≠ 0xf3 := by
          rw [← Link.step_rip hs, pc, m i byte hb]; exact ne
        have first : step bmi1 (u 0) s = some (a,[e]) := by
          rw [step, ite_eq_right (fun he => safe he.2)]
          exact Indirect.ordinary hs
        exact cons first (ih (preserved (u := u) m hs miss) hr
          (fun e he => plain _ (List.mem_cons_of_mem _ he)))

end Machine.Scan
