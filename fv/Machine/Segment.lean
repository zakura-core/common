import Isa.LinkSound

/-! Straight-line segments. Each step uses Link.stepM_at, so the instruction
is fetched from the current memory, even after a previous store. -/
namespace Machine
open Isa Isa.Core

abbrev Choices := Nat → Loc → W

def Runs (s : State) (u : Choices) (events : List Event) (post : State → Prop) : Prop :=
  ∃ t, runM X86.fetch .standard events.length u s = some (t, events) ∧ post t

theorem cons {s t : State} {u : Choices} {e : Event} {es : List Event} {P : State → Prop}
    (h : stepM X86.fetch .standard (u 0) s = some (t, e))
    (k : Runs t (fun i => u (i + 1)) es P) : Runs s u (e :: es) P := by
  obtain ⟨r, hr, hp⟩ := k
  exact ⟨r, by rw [List.length_cons, runM, h]; simp only [hr], hp⟩

def quiet (pc : W) : Event := ⟨pc, 0, 0, false, []⟩

/-- Computable witness for the decoder and *all* of the model's semantics,
including undefined flags and observer effects. -/
def decode (I : Image) (a : Nat) : Option (Micro × Nat) := do
  let (i,n) ← X86.decode (I.bytes.drop a)
  let μ ← sem (i.seenBy .standard)
  return (μ,n)

theorem stepAt {I : Image} {base : W} {a n : Nat} {s : State} {μ : Micro}
    (x : I.a64 = false) (h : decode I a = some (μ,n))
    (mem : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a) (u : Loc → W) :
    stepM X86.fetch .standard u s =
      μ.step (fun _ => 0) (base + BitVec.ofNat 64 (a+n)) u s := by
  unfold decode at h
  cases hi : X86.decode (I.bytes.drop a) with
  | none => simp [hi] at h
  | some p =>
    obtain ⟨i,m⟩ := p
    cases he : sem (i.seenBy .standard) with
    | none => simp [hi, he] at h
    | some ν =>
      simp [hi, he] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [← show I.fetch = X86.fetch by simp [Image.fetch, x]]
      exact Link.stepM_at mem (by simp [x]) (by simpa [Link.decode,x] using hi) pc he

/-- The non-faulting register-only subset. -/
def regs (sets : List (Loc × E)) (undef : List Loc := []) : Micro := { sets, undef }

def update (s : State) (nx : W) (u : Loc → W) (sets : List (Loc × E)) (undef : List Loc) : State :=
  let ev := E.eval (fun _ => 0) nx s.reg (fun _ => 0)
  ⟨setAll s.reg (sets.map (fun p => (p.1, ev p.2)) ++ undef.map (fun l => (l,u l))), s.mem, nx⟩

theorem regStep {I : Image} {base : W} {a n : Nat} {s : State}
    {sets : List (Loc × E)} {undef : List Loc} {u : Choices} {es : List Event} {P : State → Prop}
    (x : I.a64 = false) (h : decode I a = some (regs sets undef,n))
    (mem : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (next : Runs (update s (base + BitVec.ofNat 64 (a+n)) (u 0) sets undef)
      (fun i => u (i+1)) es P) : Runs s u (quiet s.rip :: es) P :=
  cons ((stepAt x h mem pc _).trans rfl) next

end Machine
