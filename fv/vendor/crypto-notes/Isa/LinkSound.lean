import Isa.Link
import Isa.AbiLemmas
/-! # From the text of a program to its bytes: what the check gives -/
set_option autoImplicit true
namespace Isa.Link
open Core

theorem is_iff {α : Type} [DecidableEq α] {a b : α} : is a b = true ↔ a = b := by simp [is]

/-! ## Expressions -/

theorem rel_eval : (rel c).eval σ base reg ld = base + c := rfl

theorem plus_eval : (plus a b c).eval σ nx reg ld = a.eval σ nx reg ld + b.eval σ nx reg ld := by
  unfold plus; split
  · simp only [rel_eval, E.eval, Op.eval, Src.eval, BitVec.add_assoc]
  · rfl

theorem norm_eval {f : Sym → Option W} {σ σ' : Sym → W} (hf : ∀ s c, f s = some c → σ s = base + c) :
    ∀ {e e' : E}, norm f n e = some e' → e'.eval σ' base reg ld = e.eval σ (base + n) reg ld
  | .src _, _, h => by cases h; rfl
  | .next, _, h => by cases h; rfl
  | .sym s, _, h => by
    obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (hf s c a).symm
  | .sel x l, _, h => by
    obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [E.eval, norm_eval hf a]
  | .op o a b c, _, h => by
    simp only [norm, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    split
    · rw [plus_eval, norm_eval hf ha, norm_eval hf hb]; rfl
    · simp only [E.eval, norm_eval hf ha, norm_eval hf hb, norm_eval hf hc]

theorem norm_all {f : Sym → Option W} {σ σ' : Sym → W} (hf : ∀ s c, f s = some c → σ s = base + c) :
    ∀ {l l' : List E}, l.mapM (norm f n) = some l' → l'.map (E.eval σ' base reg ld) = l.map (E.eval σ (base + n) reg ld)
  | [], _, h => by cases h; rfl
  | a :: r, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, r', hr, rfl⟩ := h
    simp only [List.map_cons, norm_eval hf ha, norm_all hf hr]

theorem same_eq (a b : E) (l) (h : same a b = some l) (g : ∀ z ∈ l, z.1 = z.2) : a = b := by
  fun_induction same a b generalizing l with
  | case1 o c o' c' e y o ih =>
    cases is_iff.1 e
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.1 h
    rw [ih l' h' fun z hz => g z (.tail _ hz), show y = o from g _ (.head _)]
  | case2 o a b c o' a' b' c' e _ i1 i2 i3 =>
    cases is_iff.1 e
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    simp only [List.mem_append] at g
    rw [i1 x hx fun z q => g z (.inl (.inl q)), i2 y hy fun z q => g z (.inl (.inr q)), i3 z hz fun z q => g z (.inr q)]
  | case3 => cases h
  | case4 x l1 x' l' e ih => rw [ih l h g, is_iff.1 e]
  | case5 => cases h
  | case6 => exact is_iff.1 ‹_›
  | case7 => cases h

theorem sameAll_eq : ∀ (a b : List E) (l), sameAll a b = some l → (∀ z ∈ l, z.1 = z.2) → a = b
  | [], [], _, _, _ => rfl
  | a :: r, b :: q, _, h, g => by
    simp only [sameAll, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [List.mem_append] at g
    rw [same_eq a b x hx fun z q => g z (.inl q), sameAll_eq r q y hy fun z q => g z (.inr q)]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h

theorem noSym_eval : ∀ {e : E}, noSym e = true → e.eval σ nx reg ld = e.eval σ' nx reg ld
  | .src _, _ | .next, _ => rfl
  | .sym _, h => by cases h
  | .sel x _, h => by simp only [E.eval, noSym_eval (e := x) (σ := σ) (σ' := σ') h]
  | .op _ a b c, h => by
    simp only [noSym, Bool.and_eq_true] at h
    simp only [E.eval, noSym_eval (σ := σ) (σ' := σ') h.1.1, noSym_eval (σ := σ) (σ' := σ') h.1.2, noSym_eval (σ := σ) (σ' := σ') h.2]

/-! ## Micro-operations -/

theorem blank_len {l l' : List E} (h : l.map (fun _ => E.next) = l'.map fun _ => E.next) : l.length = l'.length := by
  simpa using congrArg List.length h

theorem sets_eq {l l' : List (Loc × E)} {f g : E → W} (h : l.map (fun p => (p.1, E.next)) = l'.map fun p => (p.1, E.next))
    (v : (l.map (·.2)).map f = (l'.map (·.2)).map g) : l.map (fun p => (p.1, f p.2)) = l'.map fun p => (p.1, g p.2) := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a r ih =>
    cases l' with
    | nil => cases h
    | cons b q =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true] at h v ⊢
      exact ⟨⟨h.1, v.1⟩, ih h.2 v.2⟩

/-- Two micro-operations of one shape whose expressions have the same values differ only in where they go. -/
theorem step_congr {μ ν : Micro} (sh : mapE (fun _ => .next) μ = mapE (fun _ => .next) ν)
    (ev : ∀ ld, (exprs μ).map (E.eval σ nx s.reg ld) = (exprs ν).map (E.eval σ' nx' s.reg ld)) (h : μ.step σ nx u s = some (s', e)) :
    ∃ (F : Bool) (ld : Nat → W), ν.step σ' nx' u s = some ({ s' with rip := if F then nx' else (target ν).eval σ' nx' s.reg ld }, e) ∧
      s'.rip = (if F then nx else (target μ).eval σ nx s.reg ld) ∧ (μ.next = .fall → F = true) ∧ ∀ t, μ.next = .jump t → F = false := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  obtain ⟨acc', sets', undef', leaks', req', next'⟩ := ν
  simp only [mapE, Micro.mk.injEq] at sh
  obtain ⟨s1, s2, rfl, s3, s4, s5⟩ := sh
  have l2 : sets.length = sets'.length := by simpa using congrArg List.length s2
  have l1 : (acc.toList.flatMap fun x => x.addr :: x.store).length = (acc'.toList.flatMap fun x => x.addr :: x.store).length := by
    cases acc <;> cases acc' <;> simp at s1 ⊢; exact blank_len s1.2.2.2
  have sp (ld) := ev ld
  simp only [exprs, List.map_append] at sp
  have sp (ld) := List.append_inj (sp ld) (by simp only [List.length_append, List.length_map, l1, l2, blank_len s3, blank_len s4])
  have e5 (ld) := (sp ld).2
  have sp (ld) := List.append_inj (sp ld).1 (by simp only [List.length_append, List.length_map, l1, l2, blank_len s3])
  have e4 (ld) := (sp ld).2
  have sp (ld) := List.append_inj (sp ld).1 (by simp only [List.length_append, List.length_map, l1, l2])
  have e3 (ld) := (sp ld).2
  have sp (ld) := List.append_inj (sp ld).1 (by simp only [List.length_map, l1])
  have e2 (ld) := sets_eq s2 (sp ld).2
  have e1 (ld) := (sp ld).1
  clear sp ev
  unfold Micro.step at h ⊢
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  match acc, acc', s1 with
  | none, none, _ =>
    simp only [← e2, ← e3, ← e4] at c ⊢
    rcases next with _ | t | ⟨a, t⟩ <;> rcases next' with _ | t' | ⟨a', t'⟩ <;> simp only [reduceCtorEq] at s5 <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e5
    · exact ⟨true, fun _ => 0, if_pos c, rfl, fun _ => rfl, nofun⟩
    · exact ⟨false, _, if_pos c, rfl, nofun, fun _ _ => rfl⟩
    · exact ⟨decide (a.eval σ nx s.reg (fun _ => 0) = 0), fun _ => 0, by simp only [← e5, if_pos c, decide_eq_true_eq, target], by simp only [decide_eq_true_eq, target], nofun, nofun⟩
  | some x, some y, s1 =>
    obtain ⟨ad, sz, al, lo, st⟩ := x
    obtain ⟨ad', sz', al', lo', st'⟩ := y
    simp only [Option.map_some, Option.some.injEq, Access.mk.injEq, true_and] at s1
    obtain ⟨rfl, rfl, rfl, s1⟩ := s1
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.cons.injEq] at e1
    have em : st'.isEmpty = st.isEmpty := by have := blank_len s1; cases st <;> cases st' <;> simp_all
    simp only [← e2, ← e3, ← e4, ← (e1 _).1, ← (e1 _).2, em] at c ⊢
    rcases next with _ | t | ⟨a, t⟩ <;> rcases next' with _ | t' | ⟨a', t'⟩ <;> simp only [reduceCtorEq] at s5 <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e5
    · exact ⟨true, fun _ => 0, if_pos c, rfl, fun _ => rfl, nofun⟩
    · exact ⟨false, _, if_pos c, rfl, nofun, fun _ _ => rfl⟩
    · exact ⟨decide (a.eval σ nx s.reg (if lo = true then s.mem.word (ad.eval σ nx s.reg fun _ => 0) sz else fun _ => 0) = 0), _,
        by simp only [← e5, if_pos c, decide_eq_true_eq, target]; rfl, by simp only [decide_eq_true_eq, target], nofun, nofun⟩
  | none, some _, s1 | some _, none, s1 => cases s1

theorem step_mem {μ : Micro} (h : μ.step σ nx u s = some (s', e)) : e.rip = s.rip ∧ ∀ x, (e.isStore = true → ¬ (x - e.addr).toNat < e.size) → s'.mem x = s.mem x := by
  unfold Micro.step at h
  obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  cases μ.acc with
  | none => exact ⟨rfl, fun _ _ => rfl⟩
  | some y =>
    refine ⟨rfl, fun x q => ?_⟩
    dsimp only at q ⊢; split
    · rfl
    · exact if_neg (q (by simp_all))

theorem sem_strip (h : ¬ ((x.forPublic = true ∧ x.plainLoad = true) ∧ o.contains .reload = true)) : sem ((strip x).seenBy o) = sem (x.seenBy o) := by
  obtain ⟨mn, ops, k, z, p, e, v, w⟩ := x
  have m : Instr.effect ((strip ⟨mn, ops, k, z, p, e, v, w⟩).seenBy o) = Instr.effect (Instr.seenBy o ⟨mn, ops, k, z, p, e, v, w⟩) := by
    cases mn with
    | v m => cases m <;> rfl
    | _ => rfl
  simp only [sem, m, Instr.shown]
  congr 1; funext μ; congr 2
  congr 1; funext r
  cases r
  case reload =>
    cases p; · rfl
    by_cases q : o.contains .reload = true
    · have : Instr.plainLoad ⟨mn, ops, k, z, true, e, v, w⟩ = false := Bool.eq_false_iff.2 fun y => h ⟨⟨rfl, y⟩, q⟩
      exact congrArg (ite _ · _) ((if_neg fun y => Bool.eq_false_iff.1 this (Bool.and_eq_true_iff.1 y).1).trans (if_neg fun y => Bool.eq_false_iff.1 this (Bool.and_eq_true_iff.1 y).1).symm)
    · exact (if_neg q).trans (if_neg q).symm
  all_goals rfl

/-! ## Fetching -/

theorem decode_take (h : X86.decode bs = some (y, n)) : 0 < n ∧ n ≤ 15 ∧ n ≤ bs.length ∧
    ∀ bs', (∀ k ≤ n, bs'.take k = bs.take k) → n ≤ bs'.length → X86.decode bs' = some (y, n) := by
  unfold X86.decode at *
  obtain ⟨l, k, r, e, a, b⟩ := List.findSome?_eq_some_iff.1 h
  obtain ⟨a, c⟩ := Option.filter_eq_some_iff.1 a
  simp only [Bool.and_eq_true, beq_iff_eq, is_iff, decide_eq_true_eq] at c
  obtain ⟨rfl, c⟩ := c
  have m : n ∈ List.range' 1 15 := e ▸ List.mem_append_right _ (.head _)
  simp only [List.mem_range'_1] at m
  refine ⟨by omega, by omega, c, fun bs' t t' => List.findSome?_eq_some_iff.2 ⟨l, n, r, e, by simp [t n (Nat.le_refl _), a, t'], fun j hj => ?_⟩⟩
  have lt : j < n := (List.pairwise_append.1 (e ▸ List.pairwise_lt_range' (s := 1) (n := 15))).2.2 j hj n (.head _)
  have := b j hj
  rw [t j (by omega)]
  simpa only [show j ≤ bs.length by omega, show j ≤ bs'.length by omega] using this

variable {I : Image} {base : W} {o : Observer}

theorem at_add (base : W) (a k : Nat) : base + BitVec.ofNat 64 a + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (a + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fetch_code {m : Mem} (hm : I.In base m) (al : I.a64 = true → base.toNat % 4 = 0 ∧ a % 4 = 0) (h : decode I.a64 (I.bytes.drop a) = some (y, n)) :
    (I.fetch m).code (base + BitVec.ofNat 64 a) = some (y, base + BitVec.ofNat 64 (a + n)) ∧ 0 < n ∧ (I.a64 = true → n = 4) := by
  unfold decode at h; unfold Image.fetch
  cases e : I.a64 <;> simp only [e, Bool.false_eq_true, if_false, if_true] at h ⊢
  · obtain ⟨h0, h1, h2, h3⟩ := decode_take h
    refine ⟨?_, h0, nofun⟩
    simp only [X86.fetch]
    rw [h3 _ (fun k hk => ?_) (by simpa [Mem.bytes] using h1), Option.map_some, at_add]
    refine List.ext_getElem (by simp [Mem.bytes] at h2 ⊢; omega) fun i p q => ?_
    simp only [Mem.bytes, List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_drop, at_add]
    exact hm _ _ (List.getElem?_eq_getElem _)
  · split at h
    · rename_i b0 b1 b2 b3 r q
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have g (k : Nat) (b) (p : (b0 :: b1 :: b2 :: b3 :: r)[k]? = some b) : m (base + BitVec.ofNat 64 a + BitVec.ofNat 64 k) = b := by
        rw [at_add]; exact hm _ _ (by rw [← List.getElem?_drop, q, p])
      have g0 := g 0 _ rfl
      rw [BitVec.add_zero] at g0
      refine ⟨?_, by omega, fun _ => rfl⟩
      simp only [A64.fetch]
      rw [if_pos (by have := al e; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), g0,
        show m (_ + 1) = b1 from g 1 _ rfl, show m (_ + 2) = b2 from g 2 _ rfl, show m (_ + 3) = b3 from g 3 _ rfl, hx, ← at_add]
      rfl
    · cases h

theorem stepM_at {s : State} (hm : I.In base s.mem) (al : I.a64 = true → base.toNat % 4 = 0 ∧ a % 4 = 0) (h : decode I.a64 (I.bytes.drop a) = some (y, n))
    (r : s.rip = base + BitVec.ofNat 64 a) (hν : sem (y.seenBy o) = some ν) : stepM I.fetch o u s = ν.step (fun _ => 0) (base + BitVec.ofNat 64 (a + n)) u s := by
  have z : (I.fetch s.mem).sym = fun _ => 0 := by unfold Image.fetch; split <;> rfl
  simp only [stepM, step, Env.seenBy, r, (fetch_code hm al h).1, Option.map_some, hν, z]

theorem runM_cons (a : stepM f o (u 0) s = some (s1, e)) (b : runM f o n (fun t => u (t + 1)) s1 = some (s2, es)) : runM f o (n + 1) u s = some (s2, e :: es) := by
  simp only [runM, a, b]

theorem runM_append : ∀ {n u s s1 t1}, runM f o n u s = some (s1, t1) → runM f o k (fun t => u (t + n)) s1 = some (s2, t2) → runM f o (n + k) u s = some (s2, t1 ++ t2)
  | 0, _, _, _, _, a, b => by cases a; simpa using b
  | n + 1, u, s, _, _, a, b => by
    unfold runM at a
    split at a; · cases a
    rename_i c
    split at a; · cases a
    rename_i d
    cases a
    rw [Nat.add_right_comm]; exact runM_cons c (runM_append d b)

theorem sem_quiet (m : Instr.effect y = some μ) (h : ∀ r, LeakRule.shows y μ r = []) : sem (y.seenBy o) = some μ := by
  have : (y.seenBy o).shown μ = [] := by simp only [Instr.shown, shows_seenBy, h, ite_self, List.flatMap_eq_nil_iff, implies_true]
  simp only [sem, effect_seenBy, m, Option.map_some, this, List.append_nil]

theorem sem_nop (h : isNop y = true) : sem (y.seenBy o) = some {} := by
  simp only [isNop, Bool.or_eq_true, beq_iff_eq, is_iff] at h
  rcases h with rfl | rfl <;> exact sem_quiet rfl fun r => by cases r <;> rfl

/-- An event of the image without access or leak, by a no-op or the second word of an address. -/
def Quiet (I : Image) (base : W) (e : Event) : Prop := e.size = 0 ∧ e.leaks = [] ∧ I.Runs base e ∧
  ∃ a y n, e.rip = base + BitVec.ofNat 64 a ∧ decode I.a64 (I.bytes.drop a) = some (y, n) ∧ (isNop y = true ∧ calm I.a64 (I.bytes.drop a) = true ∨ I.a64 = true ∧ ∃ d v, y = addImm d v ∨ y = near d v)

theorem runs_at (hb : I.bytes.length ≤ 2 ^ 64) (h : decode a64 (I.bytes.drop a) = some x) : (base + BitVec.ofNat 64 a - base).toNat < I.bytes.length := by
  have : a < I.bytes.length := Nat.lt_of_not_le fun q => by rw [List.drop_eq_nil_of_le q] at h; cases a64 <;> cases h
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

/-- Steps without effect lead from the byte c to the byte b. -/
def Leads (I : Image) (o : Observer) (base : W) (c b : Nat) (L : List Event) : Prop :=
  (∀ e ∈ L, Quiet I base e) ∧ ∀ s u, I.In base s.mem → s.rip = base + BitVec.ofNat 64 c → runM I.fetch o L.length u s = some ({ s with rip := base + BitVec.ofNat 64 b }, L)

theorem Leads.refl : Leads I o base c c [] := ⟨nofun, fun _ _ _ r => r ▸ rfl⟩

theorem pads_ok (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = true → base.toNat % 4 = 0) : ∀ left skip c, (I.a64 = true → (c + skip) % 4 = 0) → pads I.a64 left skip (I.bytes.drop c) = true →
    ∃ L, Leads I o base (c + skip) (c + left) L
  | 0, skip, c, _, h => by simp only [pads, beq_iff_eq, is_iff] at h; subst h; exact ⟨[], .refl⟩
  | left + 1, skip + 1, c, al, h => by
    simp only [pads, List.tail_drop] at h
    have := pads_ok hl hb left skip (c + 1) (fun q => by have := al q; omega) h
    rwa [show c + 1 + skip = c + (skip + 1) by omega, show c + 1 + left = c + (left + 1) by omega] at this
  | left + 1, 0, c, al, h => by
    simp only [pads, List.tail_drop] at h
    split at h
    · rename_i y n d
      simp only [Bool.and_eq_true] at h
      have al' := fun q => And.intro (hb q) (al q)
      have n4 : I.a64 = true → n + 1 = 4 := fun q => by
        unfold decode at d; rw [if_pos q] at d; split at d
        · obtain ⟨_, _, d⟩ := Option.map_eq_some_iff.1 d; cases d; rfl
        · cases d
      obtain ⟨L, p, q⟩ := pads_ok hl hb left n (c + 1) (fun q => by have := al q; have := n4 q; omega) h.2
      refine ⟨⟨base + BitVec.ofNat 64 c, 0, 0, false, []⟩ :: L, fun e he => ?_, fun s u m r => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨rfl, rfl, runs_at hl d, c, _, _, rfl, d, .inl h.1⟩
        · exact p e he
      · refine runM_cons (s1 := { s with rip := base + BitVec.ofNat 64 (c + (n + 1)) }) ?_ ?_
        · rw [stepM_at m al' d r (sem_nop h.1.1), ← show s.rip = base + BitVec.ofNat 64 c from r]; rfl
        · rw [show c + (left + 1) = c + 1 + left by omega]; exact q _ _ m (by rw [show c + 1 + n = c + (n + 1) by omega])
    · cases h

theorem aim_ok (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = true → base.toNat % 4 = 0) (lt : b < 2 ^ 64) (h : aim I b sure t t' = true) : ∃ L : List Event, (∀ e ∈ L, Quiet I base e) ∧
    (∀ (s : State) u reg ld, I.In base s.mem → s.rip = t'.eval (fun _ => 0) base reg ld → runM I.fetch o L.length u s = some ({ s with rip := t.eval (fun _ => 0) base reg ld }, L)) ∧
    (L = [] ∧ sure = true ∨ ∀ reg ld, t.eval (fun _ => 0) base reg ld ≠ base + BitVec.ofNat 64 b) := by
  unfold aim at h
  split at h
  · rename_i c _ c' _
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, is_iff, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ne (q : c.toNat ≠ b) : base + c ≠ base + BitVec.ofNat 64 b := fun z => q (by rw [BitVec.add_right_inj] at z; simp [z]; omega)
    rcases h with ⟨rfl, q⟩ | ⟨q, rfl | ⟨⟨l, al⟩, p⟩⟩
    · exact ⟨[], nofun, fun s _ _ _ _ r => congrArg (fun z => some (State.mk s.reg s.mem z, [])) (show s.rip = base + c from r), .inl ⟨rfl, q⟩⟩
    · exact ⟨[], nofun, fun s _ _ _ _ r => congrArg (fun z => some (State.mk s.reg s.mem z, [])) (show s.rip = base + c from r), .inr fun _ _ => ne q⟩
    · obtain ⟨L, z, w⟩ := pads_ok (o := o) hl hb _ 0 c'.toNat (fun a => al.resolve_left (by simp [a])) p
      refine ⟨L, z, fun s u _ _ m r => ?_, .inr fun _ _ => ne q⟩
      rw [w s u m (by simpa using show s.rip = base + c' from r), show c'.toNat + (c.toNat - c'.toNat) = c.toNat by omega]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, is_iff] at h
    obtain ⟨rfl, q⟩ := h
    exact ⟨[], nofun, fun s _ _ _ _ r => r ▸ rfl, .inl ⟨rfl, q⟩⟩

/-! ## One instruction -/

/-- The event stores to no byte of the code. -/
def Misses (I : Image) (base : W) (e : Event) : Prop := e.isStore = true → ∀ k < I.bytes.length, ¬ (base + BitVec.ofNat 64 k - e.addr).toNat < e.size

theorem in_step {μ : Micro} (m : I.In base s.mem) (h : μ.step σ nx u s = some (s', e)) (q : Misses I base e) : I.In base s'.mem := fun k b hb =>
  ((step_mem h).2 _ fun st => q st k (List.getElem?_eq_some_iff.1 hb).1).trans (m k b hb)

/-- A step by x from the byte a, with the following instruction at the byte b, is a run on the bytes; its events are that of the step and some without access,
which depend on that event and the next address alone. -/
def Steps (I : Image) (o : Observer) (base : W) (x : Instr) (a b : Nat) (φ : Event → W → List Event) : Prop :=
  (∀ e r, ∀ e' ∈ φ e r, Quiet I base e') ∧
  ∀ s s' e μ (u : Nat → Loc → W), I.In base s.mem → s.rip = base + BitVec.ofNat 64 a → sem (x.seenBy o) = some μ →
    μ.step (I.symbols base).sym (base + BitVec.ofNat 64 b) (u 0) s = some (s', e) → Misses I base e →
    I.Runs base e ∧ runM I.fetch o ((φ e s'.rip).length + 1) u s = some (s', e :: φ e s'.rip)

theorem runs_step {μ : Micro} (hl : I.bytes.length ≤ 2 ^ 64) (d : decode a64 (I.bytes.drop a) = some x) (r : s.rip = base + BitVec.ofNat 64 a)
    (h : μ.step σ nx u s = some (s', e)) : I.Runs base e := by
  unfold Image.Runs; rw [(step_mem h).1, r]; exact runs_at hl d

theorem sym_off (s : Sym) : (I.symbols base).sym s = base + off I s := by cases s <;> rfl

open Classical in
theorem one_ok (hl : I.bytes.length ≤ 2 ^ 64) (al : I.a64 = true → base.toNat % 4 = 0 ∧ a % 4 = 0) (lt : b < 2 ^ 64) (pub : ¬ ((x.forPublic = true ∧ x.plainLoad = true) ∧ o.contains .reload = true))
    (h : one I o x a b (I.bytes.drop a) = some l) (g : ∀ z ∈ l, z.Holds I base) : ∃ φ, Steps I o base x a b φ := by
  unfold one at h
  split at h; · cases h
  rename_i y n d
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq, is_iff] at c
    obtain ⟨⟨_, rfl⟩, rfl⟩ := c
    split at h
    case isFalse => cases h
    rename_i q
    refine ⟨fun _ _ => [], nofun, fun s s' e μ u m r hμ st _ => ⟨runs_step hl d r st, runM_cons ?_ rfl⟩⟩
    simp only [hμ, Option.all_some, List.all_cons, Bool.and_eq_true, List.all_eq_true] at q
    obtain ⟨F, ld, p1, p2, _⟩ := step_congr (σ' := fun _ => 0) rfl (fun ld => List.map_congr_left fun z hz => noSym_eval (q.2 z hz)) st
    rw [stepM_at m al d r ((sem_strip pub).trans hμ), p1, ← noSym_eval (σ := (I.symbols base).sym) q.1, ← p2]
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨μ, hμ, ν, hν, l1, h1, l2, h2, l', h3, t, ht, t', ht', h⟩ := h
    obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, is_iff, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨sh, _⟩, le⟩, pd⟩, am⟩ := c
    have e12 : l1 = l2 := sameAll_eq _ _ _ h3 (by
      split at h
      · cases h; exact fun z hz => g _ (List.mem_map_of_mem hz)
      · split at h
        · rename_i q; simpa using q
        · cases h)
    have f1 : ∀ s c, some (off I s) = some c → (I.symbols base).sym s = base + c := fun s c q => by cases q; exact sym_off s
    have f2 : ∀ (s : Sym) (c : W), (none : Option W) = some c → (fun _ => (0 : W)) s = base + c := nofun
    obtain ⟨Lt, z1, z2, z3⟩ := aim_ok (o := o) hl (fun q => (al q).1) lt am
    obtain ⟨Lf, y1, y2⟩ : ∃ Lf, (a + n = b → Lf = []) ∧ ((∀ t, μ.next ≠ .jump t) → Leads I o base (a + n) b Lf) ∧ ∀ e ∈ Lf, Quiet I base e := by
      by_cases q : a + n = b
      · exact ⟨[], fun _ => rfl, fun _ => q ▸ .refl, nofun⟩
      rcases pd with j | pd
      · refine ⟨[], fun _ => rfl, fun w => ?_, nofun⟩
        split at j
        · exact absurd ‹_› (w _)
        · cases j
      · by_cases v : ∃ m, I.In base m
        · obtain ⟨L, w⟩ := pads_ok (o := o) hl (fun q => (al q).1) _ n a (fun q => by obtain ⟨m, v⟩ := v; have := al q; have := (fetch_code v al d).2.2 q; omega) pd
          exact ⟨L, fun w => absurd w q, fun _ => by rwa [show a + (b - a) = b by omega] at w, w.1⟩
        · exact ⟨[], fun _ => rfl, fun _ => ⟨nofun, fun s _ m => absurd ⟨_, m⟩ v⟩, nofun⟩
    refine ⟨fun _ r => if (∀ t, μ.next ≠ .jump t) ∧ r = base + BitVec.ofNat 64 b then Lf else Lt, fun _ _ e' he => ?_, fun s s' e μ' u m r hμ' st ms => ⟨runs_step hl d r st, ?_⟩⟩
    · dsimp only at he; split at he
      · exact y2.2 _ he
      · exact z1 _ he
    cases hμ.symm.trans hμ'
    obtain ⟨F, ld, p1, p2, p3, p4⟩ := step_congr (σ' := fun _ => 0) (nx' := base + BitVec.ofNat 64 (a + n)) sh
      (fun ld => by rw [← norm_all (σ' := fun _ => 0) f1 h1, e12, norm_all f2 h2]) st
    refine runM_cons ((stepM_at m al d r hν).trans p1) ?_
    have m' := in_step m st ms
    cases F
    · simp only [Bool.false_eq_true, if_false] at p2 ⊢
      rw [← norm_eval (σ' := fun _ => 0) f1 ht] at p2
      have := z2 ⟨s'.reg, s'.mem, (target ν).eval (fun _ => 0) (base + BitVec.ofNat 64 (a + n)) s.reg ld⟩ (fun t => u (t + 1)) s.reg ld m' (norm_eval (σ' := fun _ => 0) f2 ht').symm
      rw [← p2] at this
      split
      · rename_i q
        obtain ⟨rfl, sure⟩ := z3.resolve_right fun w => w _ _ (p2 ▸ q.2)
        have : a + n = b := by
          simp only [Bool.or_eq_true, beq_iff_eq, is_iff, Bool.not_eq_true'] at sure
          refine sure.resolve_right fun w => ?_
          cases nx : μ.next with
          | fall => cases p3 nx
          | jump t => exact q.1 t nx
          | branch => simp [nx] at w
        rw [y1 ‹_›]; assumption
      · exact this
    · simp only [if_true] at p2 ⊢
      have nj : ∀ t, μ.next ≠ .jump t := fun t w => by cases p4 t w
      rw [if_pos ⟨nj, p2⟩, (y2.1 nj).2 _ _ (by exact m') rfl, ← p2]

theorem pair_ok (hl : I.bytes.length ≤ 2 ^ 64) (a64 : I.a64 = true) (al : base.toNat % 4 = 0 ∧ a % 4 = 0) (d31 : d < 31) (le : a + 8 ≤ b) (pd : pads true (b - a) 8 (I.bytes.drop a) = true)
    (hx : sem (x.seenBy o) = sem ((adr d l disp).seenBy o)) (g : (Owed.pair a d (off I l + disp)).Holds I base) : ∃ φ, Steps I o base x a b φ := by
  obtain ⟨L, z, w⟩ := pads_ok (I := I) (o := o) hl (fun _ => al.1) (b - a) 8 a (fun _ => by omega) (a64 ▸ pd)
  have n31 : (d == 31) = false ∧ (d == 32) = false := by simp; omega
  have s0 : sem ((adr d l disp).seenBy o) = some { sets := [(A64.xLoc d, .add (.sym l) (.c disp))] } :=
    sem_quiet (by simp [adr, Instr.effect, A64.sem, A64.wr, n31, d31, MemOp.addr, E.trunc]) fun r => by cases r <;> first | rfl | exact ite_self _
  have s1 δ : sem ((adrp d δ).seenBy o) = some { sets := [(A64.xLoc d, .and (.add .next (.c δ)) (.c (~~~0xfff)))] } :=
    sem_quiet (by simp [adrp, Instr.effect, A64.sem, A64.wr, n31, d31, MemOp.addr, E.trunc]) fun r => by cases r <;> first | rfl | exact ite_self _
  have s2 v : sem ((addImm d v).seenBy o) = some { sets := [(A64.xLoc d, .add (.reg (A64.xLoc d)) (.c v))] } :=
    sem_quiet (by simp [addImm, Instr.effect, A64.sem, A64.wr, A64.rd, A64.src, A64.width, n31, d31, E.trunc, v.isLt]) fun r => by cases r <;> first | rfl | exact ite_self _
  have s3 δ : sem ((near d δ).seenBy o) = some { sets := [(A64.xLoc d, .add .next (.c δ))] } :=
    sem_quiet (by simp [near, Instr.effect, A64.sem, A64.wr, n31, d31, MemOp.addr, E.trunc]) fun r => by cases r <;> first | rfl | exact ite_self _
  obtain ⟨δ, v, d1, d2, g⟩ | ⟨δ, d1, -, d2, g⟩ := g
  all_goals
    refine ⟨fun _ _ => ⟨base + BitVec.ofNat 64 (a + 4), 0, 0, false, []⟩ :: L, fun _ _ e he => ?_, fun s s' e μ u m r hμ st _ => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, rfl, runs_at hl d2, a + 4, _, _, rfl, a64 ▸ d2, .inr ⟨a64, _, _, by first | exact .inl rfl | exact .inr rfl⟩⟩
      · exact z e he
    refine ⟨runs_step hl d1 r st, ?_⟩
    cases s0.symm.trans (hx.symm.trans hμ)
    cases st
    refine runM_cons ((stepM_at m (fun _ => al) (a64 ▸ d1) r (by first | exact s1 _ | exact sem_nop (by simp [isNop, is_iff]))).trans rfl)
      (runM_cons ((stepM_at (by exact m) (fun _ => ⟨al.1, by omega⟩) (a64 ▸ d2) rfl (by first | exact s2 _ | exact s3 _)).trans rfl) ?_)
    rw [w _ _ (by exact m) rfl, show a + (b - a) = b by omega]
    refine congrArg (fun z => some (State.mk z _ _, L)) (funext fun k => ?_)
    simp only [setAll, List.map, List.append_nil, E.add, E.and, E.op2, E.c, E.reg, E.eval, Src.eval, Op.eval, if_true, sym_off, BitVec.add_assoc (x := base) (y := off I l), g]
    try (split <;> rfl)

theorem ud_none (ops : List Operand) : X86.semS .ud ops = none := by
  match ops with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl

theorem row_ok (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = true → base.toNat % 4 = 0) (h : row I o x a b (I.bytes.drop a) = some l) (g : ∀ z ∈ l, z.Holds I base) :
    a < b ∧ b < 2 ^ 64 ∧ ∃ φ, Steps I o base x a b φ := by
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨⟨⟨ab, lt⟩, a4⟩, pub⟩ : ((a < b ∧ b < 2 ^ 64) ∧ (I.a64 = false ∨ a % 4 = 0)) ∧ (x.forPublic && x.plainLoad && o.contains .reload) = false := by
    simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, is_iff] using c
  have pub : ¬ ((x.forPublic = true ∧ x.plainLoad = true) ∧ o.contains .reload = true) := by simpa using pub
  have al : I.a64 = true → base.toNat % 4 = 0 ∧ a % 4 = 0 := fun q => ⟨hb q, a4.resolve_left (by simp [q])⟩
  refine ⟨ab, lt, ?_⟩
  have trap (q : Instr.effect x = none) : ∃ φ, Steps I o base x a b φ :=
    ⟨fun _ _ => [], nofun, fun _ _ _ _ _ _ _ hμ => by simp [sem, effect_seenBy, q] at hμ⟩
  clear a4 c
  split at h
  · rename_i q; exact trap (by unfold Instr.effect; rw [q]; exact ud_none _)
  · rename_i q; exact trap (by unfold Instr.effect; rw [q]; rfl)
  · split at h
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      split at h
      case isFalse => cases h
      rename_i c'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, is_iff] at c'
      cases h
      exact pair_ok hl c.1 (al c.1) c'.1.1 c.2 c'.2 ((sem_strip pub).symm.trans (c'.1.2 ▸ rfl)) (g _ (.head _))
    · exact one_ok hl al lt pub h g
  · exact one_ok hl al lt pub h g

/-! ## Programs -/

/-- Instruction number k of the text is carried out by the bytes from its place on. -/
def Row (p : Program) (I : Image) (o : Observer) (base : W) (k : Nat) : Prop :=
  ∀ x, p.code[k]? = some x → I.labels.getD k 0 < I.labels.getD (k + 1) 0 ∧ I.labels.getD (k + 1) 0 < 2 ^ 64 ∧
    ∃ φ, Steps I o base x (I.labels.getD k 0) (I.labels.getD (k + 1) 0) φ

def Linked (p : Program) (I : Image) (o : Observer) (base : W) : Prop := ∀ k, Row p I o base k

theorem rows_row : ∀ (xs : List Instr) (ps : List Nat) l, rows I o xs ps (I.bytes.drop (ps.headD 0)) = some l →
    ∀ j x, xs[j]? = some x → ∃ l' ⊆ l, row I o x (ps.getD j 0) (ps.getD (j + 1) 0) (I.bytes.drop (ps.getD j 0)) = some l'
  | [], _, _, _, _, _, hx => by cases hx
  | _ :: _, [], _, h, _, _, _ | _ :: _, [_], _, h, _, _, _ => by cases h
  | y :: xs, a :: b :: ps, _, h, j, x, hx => by
    simp only [rows, Option.bind_eq_some_iff, Option.map_eq_some_iff, List.headD_cons] at h
    obtain ⟨l1, h1, l2, h2, rfl⟩ := h
    cases j with
    | zero => cases hx; exact ⟨l1, List.subset_append_left .., h1⟩
    | succ j =>
      have : a < b := by have := (Option.ite_none_right_eq_some.1 h1).1; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1
      rw [List.drop_drop, show a + (b - a) = b by omega] at h2
      obtain ⟨l', s, r⟩ := rows_row xs (b :: ps) l2 h2 j x hx
      exact ⟨l', List.Subset.trans s (List.subset_append_right ..), r⟩

theorem part_row (h : part p I o i m = some l) (h1 : i ≤ k) (h2 : k < i + m) (hx : p.code[k]? = some x) :
    ∃ l' ⊆ l, row I o x (I.labels.getD k 0) (I.labels.getD (k + 1) 0) (I.bytes.drop (I.labels.getD k 0)) = some l' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rows_row _ (I.labels.drop i) l (by simpa [part] using h) j x (by rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, hx])
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc] using this

theorem part_ok (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = true → base.toNat % 4 = 0) (h : part p I o i m = some l) (g : ∀ z ∈ l, z.Holds I base) (k) (h1 : i ≤ k) (h2 : k < i + m) : Row p I o base k := fun x hx => by
  obtain ⟨l', s, r⟩ := part_row h h1 h2 hx
  exact row_ok hl hb r fun z hz => g z (s hz)

/-- Barriers have no effect in the model, so that no run tells them from no-ops: the bytes hold the one that the text names. -/
theorem part_idle (h : part p I o i m = some l) (h1 : i ≤ k) (h2 : k < i + m) (hx : p.code[k]? = some x) (e : sem (x.seenBy o) = some {}) :
    ∃ y n, decode I.a64 (I.bytes.drop (I.labels.getD k 0)) = some (y, n) ∧ y.mn = x.mn := by
  obtain ⟨l', -, r⟩ := part_row h h1 h2 hx
  have go (a b ws) (r : one I o x a b ws = some l') : ∃ y n, decode I.a64 ws = some (y, n) ∧ y.mn = x.mn := by
    unfold one at r
    split at r; · cases r
    refine ⟨_, _, ‹_›, ?_⟩
    split at r
    · rename_i c; simp only [Bool.and_eq_true, is_iff] at c; rw [c.2]; rfl
    · simp only [bind, Option.bind_eq_some_iff, e, Option.some.injEq] at r
      obtain ⟨_, rfl, _, _, _, _, _, _, _, _, _, _, _, _, r⟩ := r
      have c := (Option.ite_none_right_eq_some.1 r).1
      simp only [Bool.and_eq_true, Bool.or_eq_true, is_iff, idle, Bool.not_eq_true', ← Bool.not_eq_true, not_true, false_or] at c
      exact c.1.1.1.2.symm
  obtain ⟨-, r⟩ := Option.ite_none_right_eq_some.1 r
  have no (q : ∀ μ, Instr.effect x = some μ → μ.sets ≠ []) : False := by
    simp only [sem, effect_seenBy, Option.map_eq_some_iff] at e
    obtain ⟨μ, a, b⟩ := e; exact q μ a (congrArg Micro.sets b)
  split at r
  · rename_i q; exact (no fun μ a => by unfold Instr.effect at a; rw [q] at a; cases (ud_none _).symm.trans a).elim
  · rename_i q; exact (no fun μ a => by unfold Instr.effect at a; rw [q] at a; cases a).elim
  · split at r
    · have c := (Option.ite_none_right_eq_some.1 r).1
      simp only [Bool.and_eq_true, decide_eq_true_eq, is_iff] at c
      rename_i d _ _ _ _ _ _ _ q1 q2 _
      have d31 : d < 31 := c.1.1
      have n31 : (d == 31) = false ∧ (d == 32) = false := ⟨beq_false_of_ne (Nat.ne_of_lt d31), beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt d31))⟩
      refine (no fun μ a => ?_).elim
      have : Instr.effect x = Instr.effect (strip x) := by unfold Instr.effect strip; rw [q1]
      rw [this, c.1.2] at a
      simp [adr, Instr.effect, A64.sem, A64.wr, n31, c.1.1] at a
      simp [← a]
    · exact go _ _ _ r
  · exact go _ _ _ r

theorem mask_page (x : W) : x &&& ~~~0xfff#64 = BitVec.ofNat 64 (x.toNat / 4096 * 4096) := by
  have : x &&& ~~~0xfff#64 = (x >>> 12) <<< 12 := by
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      show 0xfff#64 = BitVec.ofNat 64 (2 ^ 12 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 12 <;> simp [h]; congr 1; omega
  rw [this]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

theorem page_add (base x : W) (h : base.toNat % 4096 = 0) : (base + x) &&& ~~~0xfff#64 = base + (x &&& ~~~0xfff#64) := by
  rw [mask_page, mask_page]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem Owed.holds {z : Owed} (hb : I.a64 = true → base.toNat % 4096 = 0) (h : z.ok I = true) : z.Holds I base := by
  cases z with
  | eq x y => simpa [Owed.ok, Owed.Holds] using h
  | pair a d t =>
    simp only [Owed.ok, Bool.and_eq_true] at h
    obtain ⟨a64, h⟩ := h
    split at h
    case h_2 => cases h
    rename_i d1 d2
    split at h
    case h_2 => cases h
    simp only [Bool.and_eq_true, beq_iff_eq, is_iff] at h
    obtain ⟨⟨q1, q2⟩, rfl⟩ := h
    refine .inl ⟨_, _, q1 ▸ d1, q2 ▸ d2, ?_⟩
    rw [BitVec.add_assoc base]; exact ((congrArg (· + _) (page_add _ _ (hb a64))).trans (BitVec.add_assoc ..)).symm

theorem partOk_ok (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = true → base.toNat % 4096 = 0) (h : partOk p I o i m = true) (k) (h1 : i ≤ k) (h2 : k < i + m) : Row p I o base k := by
  simp only [partOk, Option.any_eq_true, List.all_eq_true] at h
  obtain ⟨l, h, g⟩ := h
  exact part_ok hl (fun q => by have := hb q; omega) h (fun z hz => Owed.holds hb (g z hz)) k h1 h2

/-- From parts of m instructions each. -/
theorem Linked.ofParts (m n : Nat) (len : p.code.length ≤ m * n) (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = true → base.toNat % 4096 = 0) (h : ∀ j < n, partOk p I o (m * j) m = true) : Linked p I o base := fun k x hx => by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  have := Nat.div_add_mod k m; have := Nat.mod_lt k m0
  exact partOk_ok hl hb (h (k / m) (Nat.div_lt_of_lt_mul (by omega))) k (by omega) (by omega) x hx

/-! ## Runs -/

def nextRip (es : List Event) (r : W) : W := (es.head?.map (·.rip)).getD r

/-- Each event, and behind it those that Φ gives for it and the next address. -/
def expand (Φ : Event → W → List Event) : List Event → W → List Event
  | [], _ => []
  | e :: es, r => e :: Φ e (nextRip es r) ++ expand Φ es r

theorem step_rip (h : step env u s = some (s', e)) : e.rip = s.rip := by
  unfold step at h; split at h; · cases h
  split at h; · cases h
  exact (step_mem h).1

theorem run_next : ∀ {n u s s' es}, run env n u s = some (s', es) → nextRip es s'.rip = s.rip
  | 0, _, _, _, _, h => by cases h; rfl
  | n + 1, _, _, _, _, h => by
    unfold run at h; split at h; · cases h
    rename_i a; split at h; · cases h
    cases h; exact step_rip a

theorem mem_expand {P : Event → Prop} (q : ∀ e r, ∀ e' ∈ Φ e r, P e') : ∀ {es}, e ∈ expand Φ es r → e ∈ es ∨ P e
  | a :: es, h => by
    simp only [expand, List.mem_cons, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · exact .inr (q _ _ _ h)
    · exact (mem_expand q h).imp_left .inr

/-- Only what stands behind the last event depends on the last address. -/
def front (Φ : Event → W → List Event) : List Event → List Event
  | [] => []
  | [e] => [e]
  | e :: e' :: es => e :: Φ e e'.rip ++ front Φ (e' :: es)

theorem expand_eq : ∀ es, expand Φ es r = front Φ es ++ es.getLast?.toList.flatMap (Φ · r)
  | [] => rfl
  | [e] => by simp [expand, front, nextRip]
  | e :: e' :: es => by rw [expand, expand_eq (e' :: es)]; simp [front, nextRip, List.getLast?_cons_cons]

theorem idle_last {Φ : Event → W → List Event} (q : ∀ e r, ∀ e' ∈ Φ e r, Quiet I base e') (es : List Event) (r : W) : Image.Idle (es.getLast?.toList.flatMap (Φ · r)) := fun e he => by
  obtain ⟨a, _, h⟩ := List.mem_flatMap.1 he
  exact ⟨(q _ _ _ h).1, (q _ _ _ h).2.1⟩

def iter (f : α → α) : Nat → α → α
  | 0, z => z
  | t + 1, z => iter f t (f z)

/-- Whatever values u' the unspecified results take on the bytes, there are values u for the text such that its runs, which stay in the program and store to no code,
are runs on the bytes, with the same states and, but for steps without access, the same events. -/
theorem follows (L : Linked p I o base) {env : Env} (ld : Loaded env p) (sy : env.sym = (I.symbols base).sym) :
    ∃ Φ : Event → W → List Event, (∀ e r, ∀ e' ∈ Φ e r, Quiet I base e') ∧ ∀ u' s, I.In base s.mem → ∃ u, ∀ n s' es, run (env.seenBy o) n u s = some (s', es) →
      (∀ e ∈ es, Misses I base e ∧ ∃ k < p.code.length, e.rip = env.sym (.code k)) →
      runM I.fetch o (expand Φ es s'.rip).length u' s = some (s', expand Φ es s'.rip) ∧ ∀ e ∈ es, I.Runs base e := by
  have H (a : W) : ∃ φ : Event → W → List Event, (∀ e r, ∀ e' ∈ φ e r, Quiet I base e') ∧ ∀ s s' e (u : Nat → Loc → W), I.In base s.mem → s.rip = a → (∃ k < p.code.length, a = env.sym (.code k)) →
      step (env.seenBy o) (u 0) s = some (s', e) → Misses I base e → (I.Runs base e ∧ runM I.fetch o ((φ e s'.rip).length + 1) u s = some (s', e :: φ e s'.rip)) ∧ I.In base s'.mem := by
    by_cases c : ∃ k < p.code.length, a = env.sym (.code k)
    case neg => exact ⟨fun _ _ => [], nofun, fun _ _ _ _ _ _ q => absurd q c⟩
    obtain ⟨k, lt, rfl⟩ := c
    obtain ⟨_, _, φ, z, w⟩ := L k _ (List.getElem?_eq_getElem lt)
    refine ⟨φ, z, fun s s' e u m r _ st ms => ?_⟩
    simp only [step, Env.seenBy, r, ld k _ (List.getElem?_eq_getElem lt), Option.map_some] at st
    split at st; · cases st
    rw [sy] at st r
    exact ⟨w s s' e _ u m r ‹_› st ms, in_step m st ms⟩
  obtain ⟨φ, H⟩ := Classical.skolem.1 H
  refine ⟨fun e => φ e.rip e, fun e => (H e.rip).1 e, fun u' s m => ?_⟩
  let nx (z : State × (Nat → Loc → W)) : State × (Nat → Loc → W) :=
    match step (env.seenBy o) (z.2 0) z.1 with
    | some (s', e) => (s', fun t => z.2 (t + ((φ e.rip e s'.rip).length + 1)))
    | none => z
  suffices ∀ n (z : State × (Nat → Loc → W)) s' es, I.In base z.1.mem → run (env.seenBy o) n (fun t => (iter nx t z).2 0) z.1 = some (s', es) →
      (∀ e ∈ es, Misses I base e ∧ ∃ k < p.code.length, e.rip = env.sym (.code k)) →
      runM I.fetch o (expand (fun e => φ e.rip e) es s'.rip).length z.2 z.1 = some (s', expand (fun e => φ e.rip e) es s'.rip) ∧ ∀ e ∈ es, I.Runs base e from
    ⟨fun t => (iter nx t (s, u')).2 0, fun n s' es => this n (s, u') s' es m⟩
  intro n
  induction n with
  | zero => intro z s' es _ a _; cases a; exact ⟨rfl, nofun⟩
  | succ n ih =>
    intro z s' es m a E
    unfold run at a
    split at a; · cases a
    rename_i s1 e h1
    split at a; · cases a
    rename_i s2 es' h2
    cases a
    have e1 : nx z = (s1, fun t => z.2 (t + ((φ e.rip e s1.rip).length + 1))) := by simp only [nx, show step (env.seenBy o) (z.2 0) z.1 = _ from h1]
    obtain ⟨r1, m1⟩ := (H e.rip).2 z.1 s1 e z.2 m (step_rip h1).symm (E e (.head _)).2 h1 (E e (.head _)).1
    have r2 := ih (nx z) s' es' (e1 ▸ m1) (by rw [show (nx z).1 = s1 from congrArg (·.1) e1]; exact h2) fun e' he => E e' (.tail _ he)
    rw [e1] at r2
    exact ⟨by simpa only [expand, run_next h2, List.length_append, List.length_cons] using runM_append r1.2 r2.1, List.forall_mem_cons.2 ⟨r1.1, r2.2⟩⟩

/-! ## Statements -/

open Classical in
/-- The text of the program at the places of the image, and no other code. -/
noncomputable def textEnv (p : Program) (I : Image) (base : W) : Env where
  code a := if h : ∃ k < p.code.length, a = (I.symbols base).sym (.code k) then some (p.code.getD (choose h) default, (I.symbols base).sym (.code (choose h + 1))) else none
  sym := (I.symbols base).sym

theorem Linked.mono (L : Linked p I o base) (h : j < k) (lt : k ≤ p.code.length) : I.labels.getD j 0 < I.labels.getD k 0 ∧ I.labels.getD k 0 < 2 ^ 64 := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨a, b, _⟩ := L k _ (List.getElem?_eq_getElem lt)
    by_cases e : j = k
    · subst e; exact ⟨a, b⟩
    · have := ih (by omega) (by omega); omega

theorem Linked.loaded (L : Linked p I o base) : Loaded (textEnv p I base) p := fun k x hx => by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have h : ∃ j < p.code.length, (I.symbols base).sym (.code k) = (I.symbols base).sym (.code j) := ⟨k, lt, rfl⟩
  have e : Classical.choose h = k := by
    obtain ⟨a, b⟩ := Classical.choose_spec h
    generalize Classical.choose h = j at a b
    have := L.mono (j := j) (Nat.lt_succ_self _) a; have := L.mono (j := k) (Nat.lt_succ_self _) lt
    have b := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 b)
    simp only [BitVec.toNat_ofNat] at b
    rcases Nat.lt_trichotomy j k with c | c | c
    · have := L.mono c (by omega); omega
    · exact c
    · have := L.mono c (by omega); omega
  simp only [textEnv, dif_pos h, e, List.getD_eq_getElem?_getD, hx, Option.getD_some]

theorem text_seen (h : ∀ x ∈ p.code, x.sees = o) : (textEnv p I base).seenBy o = textEnv p I base := by
  simp only [Env.seenBy, textEnv]
  congr 1; funext a; split
  · rename_i q
    have lt := (Classical.choose_spec q).1
    simp only [Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some, Instr.seenBy, ← h _ (List.getElem_mem lt)]
  · rfl

theorem text_inside : ∀ {n u s s' es}, run ((textEnv p I base).seenBy o) n u s = some (s', es) → ∀ e ∈ es, ∃ k < p.code.length, e.rip = (textEnv p I base).sym (.code k)
  | 0, _, _, _, _, h, _, he => by cases h; cases he
  | n + 1, _, s, _, _, h, e, he => by
    unfold run at h; split at h; · cases h
    rename_i a; split at h; · cases h
    rename_i b; cases h
    rcases List.mem_cons.1 he with rfl | he
    · rw [step_rip a]
      refine Classical.byContradiction fun q => ?_
      simp only [step, Env.seenBy, textEnv] at a q
      rw [dif_neg q] at a; cases a
    · exact text_inside b e he

theorem misses_of {e : Event} (hb : I.At al base) (h : e.size = 0 ∨ e.isStore = false ∨
    ∃ a n, Apart base I.bytes.length a n ∧ a.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.toNat + n ∧ a.toNat + n ≤ 2 ^ 64) : Misses I base e := by
  intro st k lt
  rcases h with h | h | ⟨a, n, h, h1, h2, h3⟩
  · omega
  · simp [h] at st
  · have := hb.1; have := e.addr.isLt
    simp only [Apart] at h
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem program_data {p : Program} (h : I.data.map (·.2) = p.data) : I.program = ⟨[], p.data, []⟩ := by rw [← h]; rfl

theorem fits_ok (h : fits I al = true) : I.Possible (·.toNat % al = 0) := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨B, hB⟩ : ∃ B : W, B.toNat = 2 ^ 62 := ⟨BitVec.ofNat 64 (2 ^ 62), by decide⟩
  let has (a : W) (z : W × Data) : Bool := (a - (B + z.1)).toNat < z.2.size
  refine ⟨B, fun a => I.bytes[(a - B).toNat]?.getD (((I.data.find? (has a)).map fun z => byteOf z.2.words (a - (B + z.1)).toNat).getD 0),
    ⟨by omega, show B.toNat % al = 0 from hB ▸ h1⟩, fun k b hb => ?_, fun z hz => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 hb).1
    simp only [BitVec.add_comm B, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), hb, Option.getD_some]
  obtain ⟨⟨a1, a2⟩, a3⟩ := h4 z hz
  have e (y : W × Data) : (B + y.1).toNat = (2 ^ 62 + y.1.toNat) % 2 ^ 64 := by rw [BitVec.toNat_add, hB]
  refine ⟨e z ▸ a1, e z ▸ a2, fun k lt => ?_⟩
  have back : (B + z.1 + BitVec.ofNat 64 k - (B + z.1)).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have zl := z.1.isLt
  have pos : (B + z.1 + BitVec.ofNat 64 k - B).toNat = (z.1.toNat + k) % 2 ^ 64 := by
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only
  rw [pos]
  rcases a3 with a3 | ⟨a3, a4⟩
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨z, hz, show has (B + z.1 + BitVec.ofNat 64 k) z = true by simp only [has, back]; simpa⟩)
    have hy' := List.find?_some hy
    simp only [has, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_add (_ + z.1), e, BitVec.toNat_ofNat] at hy'
    have b2 := (h4 y (List.mem_of_find?_eq_some hy)).1.2
    have := List.Pairwise.forall_of_forall_of_flip (R := fun y z : W × Data => y = z ∨ (2 ^ 62 + y.1.toNat) % 2 ^ 64 + y.2.size ≤ (2 ^ 62 + z.1.toNat) % 2 ^ 64 ∨
      (2 ^ 62 + z.1.toNat) % 2 ^ 64 + z.2.size ≤ (2 ^ 62 + y.1.toNat) % 2 ^ 64) (fun _ _ => .inl rfl) (h3.imp .inr) (h3.imp fun q => .inr q.symm) (List.mem_of_find?_eq_some hy) hz
    obtain rfl : y = z := this.resolve_right (by omega)
    simp only [hy, Option.map_some, Option.getD_some, back]
  · have := congrArg (·[k]?) a4
    simp only [List.getElem?_take, lt, if_true, List.getElem?_drop, List.getElem?_map, List.getElem?_range lt, Option.map_some] at this
    rw [Nat.mod_eq_of_lt (by omega), this, Option.getD_some]

section
variable {al : W → Prop} {p : Program} {o' : Observer} (sees : ∀ x ∈ p.code, x.sees = o) (sub : o' ⊆ o) (dat : I.data.map (·.2) = p.data) (can : I.Possible al)
  (L : ∀ base, I.At al base → Linked p I o' base)
include sees sub dat can L

theorem valid (v : ∀ env, Loaded env p → Valid env p c f P) : I.Valid al o' c f P := ⟨can, fun base hb => by
  obtain ⟨T, v⟩ := Valid.lessen sub ((text_seen sees).symm ▸ v _ (L base hb).loaded)
  obtain ⟨Φ, z, F⟩ := follows (L base hb) (L base hb).loaded rfl
  rw [program_data dat]
  refine ⟨fun β x => front Φ (T β x), _, fun β x => idle_last z (T β x), fun β x s u' a b d m ap => ?_⟩
  obtain ⟨u, F⟩ := F u' s m
  obtain ⟨n, s', r, q, t⟩ := v β x s u ⟨a.1, a.2, a.3, a.4⟩ ⟨b.1, b.2, b.3⟩ d
  refine (F n s' _ r fun e he => ⟨misses_of hb ?_, text_inside r e he⟩).elim fun F1 F2 => ⟨_, s', _, F1, expand_eq _, ⟨q.1, q.2, q.3, q.4⟩,
    fun e he => (mem_expand z he).elim (fun h => ⟨t e h, F2 e h⟩) fun h => ⟨.inl h.1, h.2.2.1⟩⟩
  rcases t e he with h | ⟨g, hg, k, h1, h2, h3, h4⟩
  · exact .inl h
  cases st : e.isStore; · exact .inr (.inl rfl)
  have nw := a.nowrap g hg
  have w := h4 st
  have : g ∈ c.regions := (List.mem_append.1 hg).resolve_left fun q => by
    have (j) (l : List Data) : g ∉ dataRegions j l := by
      induction l generalizing j with
      | nil => nofun
      | cons y l ih => intro q; rcases List.mem_cons.1 q with rfl | q; cases w; exact ih _ q
    exact this _ _ q
  by_cases z : e.size = 0; · exact .inl z
  refine .inr (.inr ⟨_, _, ap g this w, ?_⟩)
  simp only [h3, addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩

theorem sysV (x86 : I.a64 = false) (v : ∀ env, Loaded env p → SysV env p g spec) : I.SysV al o' g spec := ⟨x86, can, fun base hb => by
  obtain ⟨T, regs, stack, v⟩ := SysV.lessen sub ((text_seen sees).symm ▸ v _ (L base hb).loaded)
  obtain ⟨Φ, z, F⟩ := follows (L base hb) (L base hb).loaded rfl
  rw [program_data dat]
  refine ⟨fun x => front Φ (T x), _, regs, stack, fun x => idle_last z (T x), fun s u' a m ap ao => ?_⟩
  obtain ⟨u, F⟩ := F u' s m
  obtain ⟨n, s', r, q, w, t, c⟩ := v s u ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩
  refine (F n s' _ r fun e he => ⟨misses_of hb ?_, text_inside r e he⟩).elim fun F1 F2 => ⟨_, s', _, (show I.fetch = X86.fetch by simp [Image.fetch, x86]) ▸ F1,
    expand_eq _, q, w, fun e he => (mem_expand z he).elim (fun h => ⟨t e h, F2 e h⟩) fun h => ⟨.inl h.1, h.2.2.1⟩, c⟩
  rcases t e he with h | h | ⟨i, b, hb, h, st⟩ | h
  · exact .inl h
  · have := a.stackRoom
    exact .inr (.inr ⟨_, _, ap, h.1, h.2, by simp only [Sig.floor, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩)
  · cases e' : e.isStore; · exact .inr (.inl rfl)
    exact .inr (.inr ⟨_, _, ao i b hb (st e'), h.1, h.2, (a.args i b hb).1⟩)
  · exact .inr (.inl h.1)⟩

theorem aapcs (a64 : I.a64 = true) (v : ∀ env, Loaded env p → A64.Aapcs env p g spec) : I.Aapcs al o' g spec := ⟨a64, can, fun base hb => by
  obtain ⟨T, regs, stack, v⟩ := A64.Aapcs.lessen sub ((text_seen sees).symm ▸ v _ (L base hb).loaded)
  obtain ⟨Φ, z, F⟩ := follows (L base hb) (L base hb).loaded rfl
  rw [program_data dat]
  refine ⟨fun x => front Φ (T x), _, regs, stack, fun x => idle_last z (T x), fun s u' a m ap ao => ?_⟩
  obtain ⟨u, F⟩ := F u' s m
  obtain ⟨n, s', r, q, w, t, c⟩ := v s u ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩
  refine (F n s' _ r fun e he => ⟨misses_of hb ?_, text_inside r e he⟩).elim fun F1 F2 => ⟨_, s', _, (show I.fetch = A64.fetch by simp [Image.fetch, a64]) ▸ F1,
    expand_eq _, q, w, fun e he => (mem_expand z he).elim (fun h => ⟨t e h, F2 e h⟩) fun h => ⟨.inl h.1, h.2.2.1⟩, c⟩
  rcases t e he with h | h | ⟨i, b, hb, h, st⟩ | h
  · exact .inl h
  · have := a.stackRoom; have := (s.reg A64.spLoc).isLt
    exact .inr (.inr ⟨_, _, ap, h.1, h.2, by simp only [A64.floor, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩)
  · cases e' : e.isStore; · exact .inr (.inl rfl)
    exact .inr (.inr ⟨_, _, ao i b hb (st e'), h.1, h.2, (a.args i b hb).1⟩)
  · exact .inr (.inl h.1)⟩

end
end Isa.Link
