import Machine.Segment

/-! Conservative extension of the x86-64 interpreter for CALL [RIP+disp32].
A step may emit multiple ordered data accesses. We reuse the upstream push
micro-operation after reading the target, with one instruction clock tick. -/
namespace Machine.Indirect
open Isa Isa.Core

def displacement (bs : List Byte) : Option W :=
  if bs.take 2 = [0xff, 0x15] ∧ 6 ≤ bs.length then
    some ((X86.Dec.imm bs 2 4).signExtend 64)
  else none

def readTarget (pc slot target : W) : Event := ⟨pc, slot, 8, false, [target]⟩

def call (s : State) (u : Loc → W) (d : W) : Option (State × List Event) := do
  let next := s.rip + 6
  let slot := next + d
  let target := s.mem.word slot 8 0
  let (t, store) ← (X86.pushWord .next (.jump (.c target))).step (fun _ => 0) next u s
  return (t, [readTarget s.rip slot target, store])

/-- Only extend a decoder miss. Faults on recognized instructions stay faults. -/
def step (u : Loc → W) (s : State) : Option (State × List Event) :=
  match (X86.fetch s.mem).code s.rip with
  | some _ => (stepM X86.fetch .standard u s).map fun (t,e) => (t,[e])
  | none => (displacement (s.mem.bytes s.rip 15)).bind (call s u)

def run : Nat → Choices → State → Option (State × List Event)
  | 0, _, s => some (s, [])
  | n+1, u, s => do
    let (t, es) ← step (u 0) s
    let (v, rest) ← run n (fun j => u (j+1)) t
    return (v, es ++ rest)

theorem ordinary {s t : State} {u : Loc → W} {e : Event}
    (h : stepM X86.fetch .standard u s = some (t,e)) :
    step u s = some (t,[e]) := by
  unfold step
  cases hc : (X86.fetch s.mem).code s.rip with
  | some => rw [h]; rfl
  | none => simp [stepM, Core.step, Env.seenBy, hc] at h

/-- An entire successful upstream run has the same state and trace here.
The extra step is optional, so this also lifts a complete suffix. -/
theorem append {n k : Nat} {s t v : State} {u : Choices} {es rest : List Event}
    (h : runM X86.fetch .standard n u s = some (t,es))
    (r : run k (fun j => u (j+n)) t = some (v,rest)) :
    run (n+k) u s = some (v,es ++ rest) := by
  induction n generalizing s u es with
  | zero =>
    simp only [runM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [Nat.zero_add]; exact r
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
        have tail := ih hr (by simpa only [Nat.add_assoc, Nat.add_comm 1] using r)
        rw [Nat.succ_add, run, ordinary hs]
        simp only [bind, Option.bind, tail, pure, List.cons_append, List.nil_append]

theorem lift {n : Nat} {s t : State} {u : Choices} {es : List Event}
    (h : runM X86.fetch .standard n u s = some (t,es)) :
    run n u s = some (t,es) := by
  simpa only [List.append_nil, Nat.add_zero] using append (k := 0) (rest := []) (v := t) h rfl

theorem tests :
    displacement [0xff,0x15,0x4c,0xb3,0x1f,0] = some 0x1fb34c ∧
    displacement [0xff,0x15,0xfa,0xff,0xff,0xff] = some (-6) ∧
    displacement [0xff,0x15,0,0,0,0x80,0x90] = some 0xffffffff80000000 ∧
    displacement [0xff,0x15,0,0,0] = none ∧
    displacement [0xff,0x25,0,0,0,0] = none ∧
    displacement [0xff,0xd0,0,0,0,0] = none := by decide +kernel

end Machine.Indirect
