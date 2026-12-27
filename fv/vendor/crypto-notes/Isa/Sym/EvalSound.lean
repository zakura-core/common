import Isa.Sym.Exec
import Isa.Sym.AppSound
/-! # Soundness of the symbolic evaluation of expressions and assignments -/
namespace Isa.Sym
open Core X86

/-- What the evaluation of expressions uses of the addresses. -/
structure Cfg.Ok (g : Cfg) (cx : Ctx) : Prop where
  al : Aligns.Ok g.al cx.β
  data : ∀ j, j < g.nData → cx.β j = cx.env.sym (.data j)
  nowrap : ∀ r ∈ g.rs, (cx.β r.base).toNat + r.hi ≤ 2 ^ 64
  idx : ∀ k l, g.idx.get k = some l → ∀ r ∈ l, r ∈ g.rs

/-- The symbolic registers describe `r`; those that are absent are as in `r0`. -/
structure RegRel (cx : Ctx) (r0 : Loc → W) (regs : Trie SV) (r : Loc → W) : Prop where
  some : ∀ l v, regs.get l = some v → v.Is cx (r l) ∧ l < Loc.count
  none : ∀ l, regs.get l = none → r l = r0 l

theorem RegRel.get {cx r0 regs r} (h : RegRel cx r0 regs r) (l : Loc) : (getReg regs l).Is cx (r l) := by
  unfold getReg
  cases e : regs.get l with
  | none => trivial
  | some v => exact (h.some l v e).1

theorem RegRel.set {cx r0 regs r} (h : RegRel cx r0 regs r) {l : Loc} {v : SV} {w : W} (hl : l < Loc.count)
    (hv : v.Is cx w) : RegRel cx r0 (regs.set l v) (fun x => if x = l then w else r x) where
  some := by
    intro k y e
    rw [Trie.get_set] at e
    by_cases c : k = l
    · simp only [c, ite_true] at e ⊢; cases e; exact ⟨hv, hl⟩
    · simp only [c, ite_false] at e ⊢; exact h.some k y e
  none := by
    intro k e
    rw [Trie.get_set] at e
    by_cases c : k = l
    · simp [c] at e
    · simp only [c, ite_false] at e ⊢; exact h.none k e

def LdIs (cx : Ctx) (ld : List SV) (f : Nat → W) : Prop := ∀ k, (ld.getD k (.c 0)).Is cx (f k)

theorem ldIs_nil (cx : Ctx) : LdIs cx [] (fun _ => 0) := fun _ => rfl

theorem srcVal_sound {cx r0 regs r ld f} (h : RegRel cx r0 regs r) (hl : LdIs cx ld f) (s : Src) :
    (srcVal regs ld s).Is cx (s.eval r f) := by
  cases s with
  | loc l => exact h.get l
  | m i => exact hl i
  | c v => rfl

theorem sameE_eq : ∀ {a b : E}, sameE a b = true → a = b
  | .src a, .src b, h => by simp [sameE] at h; rw [h]
  | .op o a b c, .op o' a' b' c', h => by
    simp only [sameE, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1, sameE_eq h.1.1.2, sameE_eq h.1.2, sameE_eq h.2]
  | .src _, .sym _, h | .src _, .next, h | .src _, .op .., h | .src _, .sel .., h
  | .sym _, _, h | .next, _, h | .sel .., _, h
  | .op .., .src _, h | .op .., .sym _, h | .op .., .next, h | .op .., .sel .., h => by simp [sameE] at h

theorem cancels_eval {o : Op} (h : cancels o = true) (x c : W) : o.eval x x c = o.eval 0 0 c := by
  cases o <;> simp [cancels] at h <;> simp [Op.eval]

theorem inside_val {g : Cfg} {cx : Ctx} (G : g.Ok cx) {b x} (h : inside g.rs b x = true) :
    (cx.β b + x).toNat = (cx.β b).toNat + x.toNat := by
  obtain ⟨r, hr, k⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at k
  have := G.nowrap r hr
  rw [k.1] at this
  rw [BitVec.toNat_add]; omega

theorem ptrOp_sound {g : Cfg} {cx : Ctx} (G : g.Ok cx) {b x o y z r v w} (e : ptrOp g.rs b x o y z = some r)
    (hy : y.Is cx v) (hz : z.Is cx w) : r.Is cx (o.eval (cx.β b + x) v w) := by
  unfold ptrOp at e
  split at e
  · split at e
    · rename_i k
      cases e
      have := inside_val G k.2
      have hx : x.toNat ≠ 0 := fun h => k.1 (BitVec.eq_of_toNat_eq h)
      have : cx.β b + x ≠ 0 := fun h => by rw [h] at this; simp at this; omega
      show W.ofBool (decide (cx.β b + x = 0)) = 0
      rw [decide_eq_false this]; rfl
    · cases e
  · split at e
    · rename_i k
      cases e; obtain ⟨rfl, rfl⟩ := k
      simp only [SV.Is] at hy; simp [SV.Is, Op.eval, hy]
    · cases e
  · split at e
    · rename_i k
      cases e; obtain ⟨rfl, rfl⟩ := k
      simp only [SV.Is] at hy; simp [SV.Is, Op.eval, hy]
    · cases e
  · split at e
    · rename_i k
      cases e; obtain ⟨rfl, rfl, k1, k2⟩ := k
      simp only [SV.Is] at hy hz
      subst hy hz
      have a := inside_val G k1
      have c := inside_val G k2
      simp only [SV.Is, Op.eval]
      rw [Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), a, c]
      congr 1
      simp
    · cases e
  · cases e

theorem mkOpG_le (g : Cfg) (o x y z) (B : Bld) : B.le (mkOpG g o x y z B).2 := by
  unfold mkOpG
  split
  · split
    · exact Bld.le_refl _
    · exact mkOp_le ..
  · exact mkOp_le ..

theorem mkOpG_sound {F} {g : Cfg} {cx : Ctx} (G : g.Ok cx) {o x y z B u v w}
    (h : (mkOpG g o x y z B).2.Holds F cx.σ) (hx : x.Is cx u) (hy : y.Is cx v) (hz : z.Is cx w) :
    (mkOpG g o x y z B).1.Is cx (o.eval u v w) := by
  revert h
  unfold mkOpG
  split
  · split
    · rename_i e
      intro _
      simp only [SV.Is] at hx
      exact hx ▸ ptrOp_sound G e hy hz
    · exact fun h => mkOp_sound G.al h hx hy hz
  · exact fun h => mkOp_sound G.al h hx hy hz

theorem andExt_eval {o a b s v} (h : andExt o a b = some (s, v)) (c : E) (sym nx r f) :
    (E.op o a b c).eval sym nx r f = Op.eval .and (s.eval r f) v 0 := by
  unfold andExt at h
  split at h
  · split at h
    · rename_i w _ _ _ _ k
      cases h
      simp only [E.eval, Op.eval, Src.eval]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, W.ext_bit, hi, decide_true, Bool.true_and, Nat.zero_add]
      by_cases hw : i < w
      · simp [hw]
      · have : v.getLsbD i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le k (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · cases h
  · cases h

theorem evalE_le (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) :
    ∀ (e : E) (B : Bld), B.le (evalE g i regs ld e B).2
  | .src _, B | .sym (.code _), B | .sym (.data _), B | .next, B => Bld.le_refl _
  | .op o a b c, B => by
    have ia := evalE_le g i regs ld a
    have ib := evalE_le g i regs ld b
    have ic := evalE_le g i regs ld c
    unfold evalE
    split
    · exact mkOpG_le ..
    split
    · exact Bld.le_trans (ic B) (mkOp_le ..)
    · simp only []
      split
      · split
        · exact Bld.le_trans (ia B) (ic _)
        · exact Bld.le_trans (ia B) (ib _)
      · exact Bld.le_trans (ia B) (Bld.le_trans (ib _) (Bld.le_trans (ic _) (mkOpG_le ..)))
  | .sel x alts, B => Bld.le_trans (evalE_le g i regs ld x B) (mkSel_le ..)

theorem evalE_sound {F} {g : Cfg} {i : Nat} {cx r0 regs r ld f} (G : g.Ok cx) (h : RegRel cx r0 regs r)
    (hl : LdIs cx ld f) : ∀ (e : E) (B : Bld), (evalE g i regs ld e B).2.Holds F cx.σ →
      (evalE g i regs ld e B).1.Is cx (e.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f)
  | .src s, _, _ => srcVal_sound h hl s
  | .sym (.code _), _, _ => rfl
  | .sym (.data j), _, _ => by
    simp only [evalE]
    split
    · rename_i c; simp [SV.Is, E.eval, G.data j c]
    · trivial
  | .next, _, _ => rfl
  | .op o a b c, B, H => by
    have ia := evalE_sound (F := F) (i := i) G h hl a
    have ib := evalE_sound (F := F) (i := i) G h hl b
    have ic := evalE_sound (F := F) (i := i) G h hl c
    have lb := evalE_le g i regs ld b
    have lc := evalE_le g i regs ld c
    revert H
    unfold evalE
    split
    · rename_i s v k
      intro H
      rw [andExt_eval k]
      exact mkOpG_sound G H (srcVal_sound h hl s) rfl rfl
    split
    · rename_i k
      intro H
      simp only [Bool.and_eq_true] at k
      have e := sameE_eq k.2
      subst e
      simp only [E.eval]
      rw [cancels_eval k.1]
      exact mkOp_sound G.al H rfl rfl (ic B ((mkOp_le ..).2 _ _ H))
    · simp only []
      split
      · rename_i v ev _ _
        split
        · rename_i v0
          intro H
          have := ia B ((lc _).2 _ _ H)
          rw [ev] at this
          simp only [SV.Is] at this
          simp only [E.eval, Op.eval, this, v0, ite_true]
          exact ic _ H
        · rename_i v0
          intro H
          have := ia B ((lb _).2 _ _ H)
          rw [ev] at this
          simp only [SV.Is] at this
          simp only [E.eval, Op.eval, this, v0, ite_false]
          exact ib _ H
      · intro H
        have h3 := (mkOpG_le ..).2 _ _ H
        have h2 := (lc _).2 _ _ h3
        have h1 := (lb _).2 _ _ h2
        exact mkOpG_sound G H (ia _ h1) (ib _ h2) (ic _ h3)
  | .sel x alts, B, H => by
    have ix := evalE_sound (F := F) (i := i) G h hl x B ((mkSel_le ..).2 _ _ H)
    refine mkSel_sound (f := fun k => (alts.getD k (.c 0)).eval r f) H ix fun k => ?_
    have : (alts.map (srcVal regs ld)).getD k (.c 0) = srcVal regs ld (alts.getD k (.c 0)) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases alts[k]? <;> rfl
    rw [this]
    exact srcVal_sound h hl _

theorem evalF_le (g : Cfg) (i regs ld e) (B : Bld) : B.le (evalF g i regs ld e B).2 :=
  Bld.le_trans (evalE_le g i regs ld e B) (force_le ..)

theorem evalF_sound {F} {g : Cfg} {i : Nat} {cx r0 regs r ld f} (G : g.Ok cx) (h : RegRel cx r0 regs r)
    (hl : LdIs cx ld f) (e : E) (B : Bld) (H : (evalF g i regs ld e B).2.Holds F cx.σ) :
    (evalF g i regs ld e B).1.Is cx (e.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f) :=
  force_sound H (evalE_sound G h hl e B ((force_le ..).2 _ _ H))

theorem evalList_le (g : Cfg) (i regs ld) : ∀ (l : List E) (B : Bld), B.le (evalList g i regs ld l B).2
  | [], _ => Bld.le_refl _
  | e :: r, B => Bld.le_trans (evalF_le g i regs ld e B) (evalList_le g i regs ld r _)

/-- The values describe the words, one by one. -/
def AllIs (cx : Ctx) : List SV → List W → Prop
  | [], [] => True
  | v :: vs, w :: ws => v.Is cx w ∧ AllIs cx vs ws
  | _, _ => False

theorem AllIs.getD {cx} : ∀ {vs ws}, AllIs cx vs ws → ∀ i, (vs.getD i (.c 0)).Is cx (ws.getD i 0)
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, 0 => h.1
  | _ :: _, _ :: _, h, i + 1 => h.2.getD i

theorem evalList_sound {F} {g : Cfg} {i : Nat} {cx r0 regs r ld f} (G : g.Ok cx) (h : RegRel cx r0 regs r)
    (hl : LdIs cx ld f) : ∀ (l : List E) (B : Bld), (evalList g i regs ld l B).2.Holds F cx.σ →
      AllIs cx (evalList g i regs ld l B).1 (l.map (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f))
  | [], _, _ => trivial
  | e :: l, B, H => ⟨evalF_sound G h hl e B ((evalList_le ..).2 _ _ H), evalList_sound G h hl l _ H⟩

theorem evalSets_sound {g : Cfg} {i : Nat} {regs ld} : ∀ {l : List (Loc × E)} {out B out' B'},
    evalSets g i regs ld l out B = some (out', B') → B.le B' ∧
      ∀ F cx r0 r f q, g.Ok cx → RegRel cx r0 regs r → LdIs cx ld f → B'.Holds F cx.σ → RegRel cx r0 out q →
        RegRel cx r0 out' (setAll q (l.map fun p => (p.1, p.2.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f)))
  | [], out, B, out', B', e => by
    cases e; exact ⟨Bld.le_refl _, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
  | (l, x) :: t, out, B, out', B', e => by
    simp only [evalSets] at e
    split at e
    · rename_i hl
      have ih := evalSets_sound e
      refine ⟨Bld.le_trans ?_ ih.1, fun F cx r0 r f q G h hld H R => ?_⟩
      · split
        · unfold evalFlag; split
          · exact Bld.le_refl _
          · exact evalE_le ..
        · exact evalF_le ..
      · refine ih.2 F cx r0 r f _ G h hld H (R.set hl ?_)
        have H1 := ih.1.2 _ _ H
        revert H1
        split
        · unfold evalFlag; split
          · exact fun _ => trivial
          · exact evalE_sound G h hld _ _
        · exact evalF_sound G h hld _ _
    · cases e

theorem setUndef_sound {cx r0} (u : Loc → W) : ∀ {l : List Loc} {out out' q}, setUndef l out = some out' →
    RegRel cx r0 out q → RegRel cx r0 out' (setAll q (l.map fun x => (x, u x)))
  | [], _, _, _, e, R => by cases e; exact R
  | x :: t, _, _, _, e, R => by
    simp only [setUndef] at e
    split at e
    · rename_i hl; exact setUndef_sound u (l := t) e (R.set (v := .poison) (w := u x) hl trivial)
    · cases e

theorem setAll_append : ∀ (a b : List (Loc × W)) (r : Loc → W), setAll r (a ++ b) = setAll (setAll r a) b
  | [], _, _ => rfl
  | _ :: a, b, _ => setAll_append a b _

/-- `T` depends on the nodes through the atoms `lk` only. -/
def Only {α : Type} (lk : List Atom) (T : (Nat → W) → (Nat → W) → α) : Prop :=
  ∀ β σ τ, (∀ a ∈ lk, a.eval σ = a.eval τ) → T β σ = T β τ

theorem Only.mono {α} {lk lk' : List Atom} {T : _ → _ → α} (h : Only lk T) (s : ∀ a ∈ lk, a ∈ lk') : Only lk' T :=
  fun β σ τ e => h β σ τ fun a ha => e a (s a ha)

theorem addLeaks_sound (env : Env) : ∀ {vs : List SV} {lk B lk' B'}, addLeaks vs lk B = some (lk', B') →
    B.le B' ∧ (∀ a ∈ lk, a ∈ lk') ∧ ∃ L, Only lk' L ∧
      ∀ F (cx : Ctx) ws, cx.env = env → B'.Holds F cx.σ → AllIs cx vs ws → ws = L cx.β cx.σ
  | [], lk, B, lk', B', e => by
    cases e
    refine ⟨Bld.le_refl _, fun _ h => h, fun _ _ => [], fun _ _ _ _ => rfl, fun _ _ ws _ _ h => ?_⟩
    cases ws with
    | nil => rfl
    | cons => cases h
  | v :: t, lk, B, lk', B', e => by
    have plain : ∀ (V : (Nat → W) → W), addLeaks t lk B = some (lk', B') →
        (∀ (cx : Ctx) w, cx.env = env → v.Is cx w → w = V cx.β) →
        B.le B' ∧ (∀ a ∈ lk, a ∈ lk') ∧ ∃ L, Only lk' L ∧
          ∀ F (cx : Ctx) ws, cx.env = env → B'.Holds F cx.σ → AllIs cx (v :: t) ws → ws = L cx.β cx.σ := by
      intro V e hv
      obtain ⟨h1, h2, L, h3, h4⟩ := addLeaks_sound env e
      refine ⟨h1, h2, fun β σ => V β :: L β σ, fun β σ τ k => by simp only [h3 β σ τ k], fun F cx ws he H A => ?_⟩
      cases ws with
      | nil => cases A
      | cons w ws => rw [hv cx w he A.1, h4 F cx ws he H A.2]
    have atom : (match toAtom v B with
          | none => none
          | some (a, B) => addLeaks t (a :: lk) B) = some (lk', B') →
        B.le B' ∧ (∀ a ∈ lk, a ∈ lk') ∧ ∃ L, Only lk' L ∧
          ∀ F (cx : Ctx) ws, cx.env = env → B'.Holds F cx.σ → AllIs cx (v :: t) ws → ws = L cx.β cx.σ := by
      intro e
      split at e
      · cases e
      · rename_i a B1 ea
        obtain ⟨k1, k2⟩ := toAtom_sound ea
        obtain ⟨h1, h2, L, h3, h4⟩ := addLeaks_sound env e
        refine ⟨Bld.le_trans k1 h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), fun β σ => a.eval σ :: L β σ,
          fun β σ τ k => by simp only [h3 β σ τ k, k a (h2 a (List.mem_cons_self ..))], fun F cx ws he H A => ?_⟩
        cases ws with
        | nil => cases A
        | cons w ws =>
          show w :: ws = a.eval cx.σ :: L cx.β cx.σ
          rw [k2 F cx w (h1.2 _ _ H) A.1, ← h4 F cx ws he H A.2]
    cases v with
    | c x => exact plain (fun _ => x) e fun _ _ _ h => h
    | p b o => exact plain (fun β => β b + o) e fun _ _ _ h => h
    | code i => exact plain (fun _ => env.sym (.code i)) e fun _ _ he h => he ▸ h
    | cp i o => exact plain (fun _ => env.sym (.code i) + o) e fun _ _ he h => he ▸ h
    | _ => exact atom e

theorem addAsserts_sound : ∀ {vs : List SV} {B B'}, addAsserts vs B = some B' →
    B.le B' ∧ ∀ F (cx : Ctx) ws, B'.Holds F cx.σ → AllIs cx vs ws → ws.all (· != 0) = true
  | [], B, B', e => by
    cases e
    refine ⟨Bld.le_refl _, fun _ _ ws _ h => ?_⟩
    cases ws with
    | nil => rfl
    | cons => cases h
  | v :: t, B, B', e => by
    simp only [addAsserts] at e
    split at e
    · cases e
    · rename_i x B1 ea
      obtain ⟨k1, k2⟩ := toAtom_sound ea
      split at e
      · cases e
      rename_i hx
      obtain ⟨h1, h2⟩ := addAsserts_sound e
      refine ⟨Bld.le_trans k1 h1, fun F cx ws H A => ?_⟩
      cases ws with
      | nil => cases A
      | cons w ws =>
        have : x = w := k2 F cx w (h1.2 _ _ H) A.1
        simp only [List.all_cons, h2 F cx ws H A.2, Bool.and_true, bne_iff_ne, ne_eq]
        exact this ▸ hx
    · rename_i a B1 _ ea
      obtain ⟨k1, k2⟩ := toAtom_sound ea
      obtain ⟨h1, h2⟩ := addAsserts_sound e
      refine ⟨Bld.le_trans k1 (Bld.le_trans (Bld.le_push _ _) h1), fun F cx ws H A => ?_⟩
      cases ws with
      | nil => cases A
      | cons w ws =>
        have H1 := h1.2 _ _ H
        have : a.eval cx.σ = w := k2 F cx w ((Bld.le_push _ _).2 _ _ H1) A.1
        simp only [List.all_cons, h2 F cx ws H A.2, Bool.and_true, bne_iff_ne, ne_eq]
        exact this ▸ H1.push.2

/-- The contract of `u` is valid for function number `u.f` of the first `u.nArg` inputs. -/
def Use.Valid (env : Env) (p : Program) (F : Calls) (u : Use) : Prop :=
  Isa.Valid env p u.c (fun x => F.fn u.f (x.take u.nArg)) (fun x => F.pre u.f (x.take u.nArg))

/-- The fixed part of a run belongs to a loaded program and valid contracts. -/
structure Cfg.WF (g : Cfg) (env : Env) (F : Calls) : Prop where
  loaded : Loaded env g.p
  nData : g.nData = g.p.data.length
  code : ∀ i, g.code.get i = g.p.code[i]?
  rs : g.rs = g.c.all g.p
  al : g.al = g.c.aligns ++ dataAligns 0 g.p.data
  regions : regionsOk g.p g.c = true
  uses : ∀ i l, g.uses.get i = some l → ∀ u ∈ l, u.Valid env g.p F
  idx : g.idx = index g.nData g.rs

/-- The reserved bases are the addresses of the instructions. -/
def CodeOk (env : Env) (β : Nat → W) : Prop := ∀ i, β (codeBase + i) = env.sym (.code i)

theorem asPtr_sound {cx : Ctx} (K : CodeOk cx.env cx.β) {v : SV} {w} (h : v.Is cx w) : (asPtr v).Is cx w := by
  cases v with
  | code i => simp only [asPtr, SV.Is] at h ⊢; rw [h, K i]; simp
  | cp i o => simp only [asPtr, SV.Is] at h ⊢; rw [h, K i]
  | _ => exact h

theorem unPtr_sound {cx : Ctx} (K : CodeOk cx.env cx.β) {v : SV} {w} (h : v.Is cx w) : (unPtr v).Is cx w := by
  cases v with
  | p b o =>
    simp only [unPtr]
    split
    · exact h
    · rename_i c
      have := K (b - codeBase)
      rw [show codeBase + (b - codeBase) = b by omega] at this
      split
      · rename_i z
        simp only [SV.Is] at h ⊢; rw [h, z, this]; simp
      · simp only [SV.Is] at h ⊢; rw [h, this]
  | _ => exact h

/-- The symbolic state describes `s`, which has come from `s0`. -/
structure St.Rel (cx : Ctx) (g : Cfg) (s0 : State) (S : St) (s : State) : Prop where
  rip : S.rip.Is cx s.rip
  regs : RegRel cx s0.reg S.regs s.reg
  mem : SMem.Rel cx g.rs s0.mem S.mem s.mem
  code : CodeOk cx.env cx.β

/-- The machine follows the symbolic run from `S` to `S'`, with a trace that depends on the bases and the
observed atoms only. -/
def Follows (env : Env) (g : Cfg) (F : Calls) (S S' : St) : Prop :=
  S.B.le S'.B ∧ (∀ a ∈ S.leaks, a ∈ S'.leaks) ∧ ∃ T : (Nat → W) → (Nat → W) → List Event, Only S'.leaks T ∧
    ∀ (cx : Ctx) s0 s u, cx.env = env → Layout env g.p g.c cx.β → DataIn g.p cx.β s0.mem → S'.B.Holds F cx.σ →
      S.Rel cx g s0 s → ∃ n s', run env n u s = some (s', T cx.β cx.σ) ∧ S'.Rel cx g s0 s' ∧
        ∀ e ∈ T cx.β cx.σ, Event.Safe cx.β g.rs e

theorem idxAdd_sub {rs : List Region} {r : Region} (hr : r ∈ rs) : ∀ {n blk t},
    (∀ k l, t.get k = some l → ∀ x ∈ l, x ∈ rs) → ∀ k l, (idxAdd r n blk t).get k = some l → ∀ x ∈ l, x ∈ rs
  | 0, _, _, h => h
  | n + 1, blk, t, h => idxAdd_sub hr (n := n) fun k l e x hx => by
    rw [Trie.get_set] at e
    split at e
    · cases e
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hr
      · cases e' : t.get (idxKey r.base blk) with
        | none => rw [e'] at hx; cases hx
        | some l => rw [e'] at hx; exact h _ l e' x hx
    · exact h k l e x hx

theorem index_sub {n : Nat} : ∀ {rs : List Region} k l, (index n rs).get k = some l → ∀ x ∈ l, x ∈ rs
  | [], k, l, e => by simp [index] at e
  | r :: t, k, l, e => by
    have ih : ∀ k l, (index n t).get k = some l → ∀ x ∈ l, x ∈ r :: t :=
      fun k l e x hx => List.mem_cons_of_mem _ (index_sub k l e x hx)
    simp only [index] at e
    split at e <;> exact idxAdd_sub (List.mem_cons_self ..) ih k l e

theorem accFast_sound {g : Cfg} {cx : Ctx} (G : g.Ok cx) {b o size st} (h : accFast g b o size st = true) :
    accOk g.rs b o size st = true := by
  unfold accFast at h
  split at h
  · rename_i l e
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨r, hr, k⟩ := accOk_iff.1 h
      exact accOk_iff.2 ⟨r, G.idx _ l e r hr, k⟩
    · exact h
  · exact h

theorem Cfg.WF.ok {g : Cfg} {F} {cx : Ctx} (h : g.WF cx.env F) (L : Layout cx.env g.p g.c cx.β) : g.Ok cx where
  al := h.al ▸ L.alignsOk
  data := fun j hj => by
    rw [h.nData] at hj
    exact (L.data j _ (List.getElem?_eq_getElem hj)).1
  nowrap := h.rs ▸ L.nowrap
  idx := h.idx ▸ index_sub

end Isa.Sym
