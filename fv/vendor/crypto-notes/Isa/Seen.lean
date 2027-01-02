import Isa.Abi
import Isa.A64.Abi
/-!
# Observers compared

The observer has no part in what a run computes, and an observer with fewer rules sees a function of what one with more rules sees.
So a claim of constant time for an observer holds for each observer with fewer rules.
-/
namespace Isa
open Core

theorem Core.effect_seenBy (o : Observer) (i : Instr) : Instr.effect (i.seenBy o) = Instr.effect i := by
  obtain ⟨mn, ops, k, z, p, e, v, s⟩ := i
  cases mn with
  | v m => cases m <;> rfl
  | _ => rfl

theorem Core.shows_seenBy (o : Observer) (i : Instr) (μ : Micro) (r : LeakRule) : r.shows (i.seenBy o) μ = r.shows i μ := by
  cases r <;> rfl

/-- The members of a list at the places that are marked. -/
def Seen.keep {α : Type} : List Bool → List α → List α
  | b :: bs, x :: xs => if b then x :: Seen.keep bs xs else Seen.keep bs xs
  | _, _ => []

theorem Seen.keep_replicate {α : Type} (b : Bool) (bs : List Bool) (l r : List α) :
    Seen.keep (List.replicate l.length b ++ bs) (l ++ r) = (if b then l else []) ++ Seen.keep bs r := by
  induction l with
  | nil => simp
  | cons x l ih => cases b <;> simp_all [List.replicate_succ, Seen.keep]

/-- The places, among the words shown to o, of those that o' is shown too. -/
def Seen.marks (o o' : Observer) (i : Instr) (μ : Micro) (rs : List LeakRule) : List Bool :=
  rs.flatMap fun r => if o.contains r then List.replicate (r.shows i μ).length (o'.contains r) else []

theorem Seen.keep_marks {o o' : Observer} (h : o' ⊆ o) (i : Instr) (μ : Micro) (f : E → W) (rs : List LeakRule) :
    Seen.keep (Seen.marks o o' i μ rs) ((rs.flatMap fun r => if o.contains r then r.shows i μ else []).map f) =
      (rs.flatMap fun r => if o'.contains r then r.shows i μ else []).map f := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [Seen.marks, List.flatMap_cons, List.map_append] at ih ⊢
    by_cases a : o.contains r = true
    · have := Seen.keep_replicate (o'.contains r) (Seen.marks o o' i μ rs) ((r.shows i μ).map f) ((rs.flatMap fun r => if o.contains r then r.shows i μ else []).map f)
      simp only [List.length_map, Seen.marks] at this
      rw [if_pos a, if_pos a, this, ih]; split <;> rfl
    · have b : ¬ o'.contains r = true := fun b => a (List.contains_iff_mem.2 (h (List.contains_iff_mem.1 b)))
      rw [if_neg a, if_neg a, if_neg b]; exact ih

/-- What o' sees of an event that o has seen. -/
def lessen (env : Env) (o o' : Observer) (e : Event) : Event :=
  match (env.code e.rip).bind fun x => (Instr.effect x.1).map (x.1, ·) with
  | some (i, μ) => { e with leaks := Seen.keep (List.replicate μ.leaks.length true ++ Seen.marks o o' i μ LeakRule.all) e.leaks }
  | none => e

theorem lessen_place (env o o' e) : (lessen env o o' e).addr = e.addr ∧ (lessen env o o' e).size = e.size ∧
    (lessen env o o' e).isStore = e.isStore ∧ (lessen env o o' e).rip = e.rip := by
  unfold lessen; split <;> simp

theorem step_leaks (μ : Micro) (sym nx u s) : ∃ f : E → W, ∃ g : List W → Option (State × Event),
    (∀ l, Micro.step { μ with leaks := l } sym nx u s = g (l.map f)) ∧
    ∀ l l' s' e, g l = some (s', e) → e.rip = s.rip ∧ e.leaks = l ∧ g l' = some (s', { e with leaks := l' }) := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  refine ⟨?f, fun w => (Micro.step ⟨acc, sets, undef, [], req, next⟩ sym nx u s).map fun x => (x.1, { x.2 with leaks := w }), fun l => ?_, ?_⟩
  case f => exact E.eval sym nx s.reg (acc.elim (fun _ => 0) fun x => if x.load then s.mem.word (x.addr.eval sym nx s.reg fun _ => 0) x.size else fun _ => 0)
  · cases acc <;> simp only [Micro.step, apply_ite (Option.map _), Option.map_some, Option.map_none] <;> rfl
  · intro l l' s' e h
    obtain ⟨x, a, b⟩ := Option.map_eq_some_iff.1 h
    cases b
    refine ⟨?_, rfl, by simp [a]⟩
    unfold Micro.step at a
    obtain ⟨_, a⟩ := Option.ite_none_right_eq_some.1 a
    cases a; cases acc <;> rfl

theorem step_lessen {o o' : Observer} (h : o' ⊆ o) {env : Env} {u s s' e} (a : step (env.seenBy o) u s = some (s', e)) :
    step (env.seenBy o') u s = some (s', lessen env o o' e) := by
  unfold step at *
  simp only [Env.seenBy] at *
  cases c : env.code s.rip with
  | none => simp [c] at a
  | some x =>
    cases m : Instr.effect x.1 with
    | none => simp [c, m, sem, effect_seenBy] at a
    | some μ =>
      obtain ⟨f, g, e1, e2⟩ := step_leaks μ env.sym x.2 u s
      simp only [c, m, sem, effect_seenBy, Option.map_some, e1] at a ⊢
      obtain ⟨r, l, n⟩ := e2 _ _ _ _ a
      rw [n, lessen, r, c]
      simp only [Option.bind_some, m, Option.map_some, l, List.map_append, Instr.shown, shows_seenBy]
      have := Seen.keep_replicate true (Seen.marks o o' x.1 μ LeakRule.all) (μ.leaks.map f)
      simp only [List.length_map] at this
      simp only [Instr.seenBy] at this ⊢
      rw [this]; exact congrArg (fun t => some (s', { e with rip := s.rip, leaks := μ.leaks.map f ++ t })) (Seen.keep_marks h x.1 μ f LeakRule.all).symm

/-- The same states, and events that are a function of those that the stronger observer sees. -/
theorem run_lessen {o o' : Observer} (h : o' ⊆ o) {env : Env} : ∀ {n u s s' es}, run (env.seenBy o) n u s = some (s', es) →
    run (env.seenBy o') n u s = some (s', es.map (lessen env o o'))
  | 0, _, _, _, _, a => by cases a; rfl
  | n + 1, u, s, s', es, a => by
    unfold run at a ⊢
    split at a; · cases a
    rename_i b
    split at a; · cases a
    rename_i c
    cases a
    simp only [step_lessen h b, run_lessen h c, List.map_cons]

theorem step_state (o o' : Observer) (env : Env) (u s) : (step (env.seenBy o) u s).map (·.1) = (step (env.seenBy o') u s).map (·.1) := by
  have all (o : Observer) : (step (env.seenBy o) u s).map (·.1) = (step (env.seenBy []) u s).map (·.1) := by
    cases a : step (env.seenBy o) u s with
    | some x => rw [step_lessen (List.nil_subset o) (s' := x.1) (e := x.2) a]; rfl
    | none =>
      unfold step at *
      simp only [Env.seenBy] at *
      cases c : env.code s.rip with
      | none => simp
      | some x =>
        cases m : Instr.effect x.1 with
        | none => simp [m, sem, effect_seenBy]
        | some μ =>
          obtain ⟨f, g, e1, e2⟩ := step_leaks μ env.sym x.2 u s
          simp only [c, m, sem, effect_seenBy, Option.map_some, e1] at a ⊢
          generalize List.map f _ = l
          cases b : g l with
          | none => rfl
          | some y => rw [(e2 l _ y.1 y.2 b).2.2] at a; cases a
  rw [all o, all o']

/-- The observer has no part in what a run computes. -/
theorem run_state (o o' : Observer) (env : Env) : ∀ n u s, (run (env.seenBy o) n u s).map (·.1) = (run (env.seenBy o') n u s).map (·.1)
  | 0, _, _ => rfl
  | n + 1, u, s => by
    have h := step_state o o' env (u 0) s
    unfold run
    cases a : step (env.seenBy o) (u 0) s <;> cases b : step (env.seenBy o') (u 0) s <;> simp only [a, b, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at h ⊢
    rename_i x y
    have ih := run_state o o' env n (fun t => u (t + 1)) x.1
    rw [← h]
    cases c : run (env.seenBy o) n (fun t => u (t + 1)) x.1 <;> cases d : run (env.seenBy o') n (fun t => u (t + 1)) x.1 <;> simp_all

theorem Loaded.seenBy {env : Env} {p : Program} (o : Observer) (h : Loaded env p) : Loaded (env.seenBy o) (p.seenBy o) := by
  intro i ins a
  simp only [Program.seenBy, List.getElem?_map, Option.map_eq_some_iff] at a
  obtain ⟨x, a, rfl⟩ := a
  simp [Env.seenBy, h i x a]

theorem Valid.lessen {o o' : Observer} (h : o' ⊆ o) {env : Env} {p c f P} (v : Valid (env.seenBy o) p c f P) : Valid (env.seenBy o') p c f P := by
  obtain ⟨T, v⟩ := v
  refine ⟨fun β x => (T β x).map (Isa.lessen env o o'), fun β x s u a b d => ?_⟩
  obtain ⟨n, s', r, q, t⟩ := v β x s u ⟨a.1, a.2, a.3, a.4⟩ ⟨b.1, b.2, b.3⟩ d
  refine ⟨n, s', run_lessen h r, ⟨q.1, q.2, q.3, q.4⟩, fun e he => ?_⟩
  obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 he
  obtain ⟨p1, p2, p3, _⟩ := lessen_place env o o' e0
  simpa only [Event.Safe, Env.seenBy, p1, p2, p3] using t e0 h0

theorem SysV.lessen {o o' : Observer} (h : o' ⊆ o) {env : Env} {p g spec} (v : SysV (env.seenBy o) p g spec) : SysV (env.seenBy o') p g spec := by
  obtain ⟨T, regs, stack, v⟩ := v
  refine ⟨fun x => (T x).map (Isa.lessen env o o'), regs, stack, fun s u a => ?_⟩
  obtain ⟨n, s', r, q, w, t, c⟩ := v s u ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩
  refine ⟨n, s', run_lessen h r, q, w, fun e he => ?_, c⟩
  obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 he
  obtain ⟨p1, p2, p3, _⟩ := lessen_place env o o' e0
  simpa only [Sig.Safe, Env.seenBy, p1, p2, p3] using t e0 h0

theorem A64.Aapcs.lessen {o o' : Observer} (h : o' ⊆ o) {env : Env} {p g spec} (v : A64.Aapcs (env.seenBy o) p g spec) : A64.Aapcs (env.seenBy o') p g spec := by
  obtain ⟨T, regs, stack, v⟩ := v
  refine ⟨fun x => (T x).map (Isa.lessen env o o'), regs, stack, fun s u a => ?_⟩
  obtain ⟨n, s', r, q, w, t, c⟩ := v s u ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩
  refine ⟨n, s', run_lessen h r, q, w, fun e he => ?_, c⟩
  obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 he
  obtain ⟨p1, p2, p3, _⟩ := lessen_place env o o' e0
  simpa only [A64.Safe, Env.seenBy, p1, p2, p3] using t e0 h0

/-! A claim that names its observer has the form `Loaded env p → SysV (env.seenBy o) p g spec`.  It follows from the claim on `p.seenBy o` that the checkers prove. -/

theorem Valid.named {o o' : Observer} (h : o' ⊆ o) {p : Program} {c f P} (v : ∀ env, Loaded env (p.seenBy o) → Valid env (p.seenBy o) c f P) {env : Env} (l : Loaded env p) :
    Valid (env.seenBy o') p c f P := by
  obtain ⟨T, v⟩ := (v _ (Loaded.seenBy o l)).lessen h
  refine ⟨T, fun β x s u a b d => ?_⟩
  obtain ⟨n, s', r, q, t⟩ := v β x s u ⟨a.1, a.2, a.3, a.4⟩ ⟨b.1, b.2, b.3⟩ d
  exact ⟨n, s', r, ⟨q.1, q.2, q.3, q.4⟩, t⟩

theorem SysV.named {o o' : Observer} (h : o' ⊆ o) {p : Program} {g spec} (v : ∀ env, Loaded env (p.seenBy o) → SysV env (p.seenBy o) g spec) {env : Env} (l : Loaded env p) :
    SysV (env.seenBy o') p g spec := by
  obtain ⟨T, regs, stack, v⟩ := (v _ (Loaded.seenBy o l)).lessen h
  exact ⟨T, regs, stack, fun s u a => v s u ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩⟩

theorem A64.Aapcs.named {o o' : Observer} (h : o' ⊆ o) {p : Program} {g spec} (v : ∀ env, Loaded env (p.seenBy o) → A64.Aapcs env (p.seenBy o) g spec) {env : Env}
    (l : Loaded env p) : A64.Aapcs (env.seenBy o') p g spec := by
  obtain ⟨T, regs, stack, v⟩ := (v _ (Loaded.seenBy o l)).lessen h
  exact ⟨T, regs, stack, fun s u a => v s u ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩⟩

end Isa
