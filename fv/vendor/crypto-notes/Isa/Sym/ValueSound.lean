import Isa.Sym.SimpSound
/-! # Soundness of the operations on symbolic values -/
namespace Isa.Sym

theorem Bld.le_refl (b : Bld) : b.le b := ⟨rfl, fun _ _ h => h⟩
theorem Bld.le_trans {a b c : Bld} (h : a.le b) (k : b.le c) : a.le c :=
  ⟨k.1.trans h.1, fun F σ x => h.2 F σ (k.2 F σ x)⟩
theorem Bld.le_push (b : Bld) (s : Stmt) : b.le (b.push s) :=
  ⟨rfl, fun _ _ h e he => h e (List.mem_cons_of_mem _ he)⟩
@[simp] theorem Bld.push_next (b : Bld) (s : Stmt) : (b.push s).next = b.next + s.width := rfl
@[simp] theorem Bld.push_rev (b : Bld) (s : Stmt) : (b.push s).rev = (b.next, s) :: b.rev := rfl
theorem Bld.Holds.push {F σ} {b : Bld} {s : Stmt} (h : (b.push s).Holds F σ) : s.Sat F σ b.next ∧ s.Ok F σ :=
  h (b.next, s) (List.mem_cons_self ..)

theorem Bld.Holds.mono {F σ} {b b' : Bld} (h : b.le b') (k : b'.Holds F σ) : b.Holds F σ := h.2 F σ k

theorem Bld.holds_of_sat {F σ} (b : Bld) (h : Sat F σ b.base b.body) (k : Ok F σ b.body) : b.Holds F σ :=
  Bld.holds_of_sat' b h k

theorem residueOk_sound {k : Aligns} {β b o m r} (hk : k.Ok β) (h : residueOk k b o m r = true) :
    (β b + o).toNat % m = r := residueOk_sound' hk h

theorem alignOk_sound {k : Aligns} {β b o m} (hk : k.Ok β) (h : alignOk k b o m = true) :
    (β b + o).toNat % m = 0 := residueOk_sound hk h

theorem emitCat_le (l : List Slice) (b : Bld) : b.le (emitCat l b).2 := by
  unfold emitCat
  split
  · exact b.le_refl
  · exact b.le_refl
  · unfold emitNew
    split
    · exact b.le_refl
    · exact Bld.node_le ..

theorem flag_bit {σ : Nat → W} {o : Op} {i : Nat} {a b c : W} (h : o.isLazy = true) (e : σ i = o.eval a b c) :
    catEval σ [⟨.n i, 0, 1⟩] = σ i := by
  have : ∃ t, σ i = W.ofBool t := by
    rw [e]; cases o <;> first | (cases h; done) | exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := this
  cases t <;> simp [catEval, catNat, Atom.eval, ht, W.ofBool]

theorem flag?_sound {F σ} {l : List Slice} {b : Bld} {i} (e : flag? l b = some i) (h : b.Holds F σ) :
    σ i = catEval σ l := by
  unfold flag? at e
  split at e
  · rename_i j lo len
    cases e3 : Nat.beq len 1 <;> rw [e3] at e
    · cases e
    cases e2 : Nat.beq lo 0 <;> rw [e2] at e
    · cases e
    cases Nat.eq_of_beq_eq_true e2
    cases Nat.eq_of_beq_eq_true e3
    cases e1 : (b.flags.get j).any Stmt.isFlag <;> rw [e1] at e <;> cases e
    obtain ⟨s, h0, h1⟩ := (Option.any_eq_true _ _).1 e1
    have h2 := b.inv.flags _ _ h0
    cases s <;> try cases h1
    exact (flag_bit h1 (h _ h2).1).symm
  · cases e

theorem emitCat_sound {F σ} {l : List Slice} {b : Bld} (h : (emitCat l b).2.Holds F σ) :
    (emitCat l b).1.eval σ = catEval σ l := by
  revert h
  unfold emitCat
  split
  · exact fun _ => ofNorm_c ‹_›
  · exact fun _ => ofNorm_n ‹_›
  · unfold emitNew
    split
    · exact flag?_sound ‹_›
    · exact Bld.node_sat

theorem emitOp_eq (o : Op) (x y z : List Slice) (b : Bld) : emitOp o x y z b =
    let rx := emitCat x b
    let ry := emitCat y rx.2
    let rz := emitCat z ry.2
    rz.2.node (bif rx.1.after ry.1 && o.comm then .op o ry.1 rx.1 rz.1 else .op o rx.1 ry.1 rz.1) := by
  simp only [emitOp]
  cases (emitCat x b).1.after (emitCat y (emitCat x b).2).1 <;> cases o.comm <;> rfl

theorem emitOp_le (o : Op) (x y z : List Slice) (b : Bld) : b.le (emitOp o x y z b).2 := by
  rw [emitOp_eq]
  exact Bld.le_trans (emitCat_le x b) (Bld.le_trans (emitCat_le y _) (Bld.le_trans (emitCat_le z _) (Bld.node_le ..)))

theorem emitOp_sound {F σ} {o : Op} {x y z : List Slice} {b : Bld} (h : (emitOp o x y z b).2.Holds F σ) :
    σ (emitOp o x y z b).1 = o.eval (catEval σ x) (catEval σ y) (catEval σ z) := by
  rw [emitOp_eq] at h ⊢
  have h3 := Bld.Holds.mono (Bld.node_le ..) h
  have h2 := Bld.Holds.mono (emitCat_le ..) h3
  have h1 := Bld.Holds.mono (emitCat_le ..) h2
  have h4 := Bld.node_sat h
  rw [← emitCat_sound h1, ← emitCat_sound h2, ← emitCat_sound h3]
  dsimp only
  revert h4
  cases e : (emitCat x b).1.after (emitCat y (emitCat x b).2).1 && o.comm
  · exact id
  · intro h4
    rw [Op.comm_sound (Bool.and_eq_true _ _ ▸ e).2]
    exact h4

theorem force_le (v : SV) (b : Bld) : b.le (force v b).2 := by
  unfold force
  split
  · exact emitOp_le ..
  · exact b.le_refl

theorem force_sound {F} {cx : Ctx} {v : SV} {b : Bld} {w} (h : (force v b).2.Holds F cx.σ) (hv : v.Is cx w) :
    (force v b).1.Is cx w := by
  cases v <;> try exact hv
  rename_i o _ _ _
  have h1 := emitOp_sound h
  simp only [force]
  cases e : o.isLazy
  · exact Eq.trans hv h1.symm
  · exact Eq.trans hv (h1.symm.trans (flag_bit e h1).symm)

theorem toAtom_sound {v : SV} {b b' : Bld} {a} (e : toAtom v b = some (a, b')) :
    b.le b' ∧ ∀ F (cx : Ctx) w, b'.Holds F cx.σ → v.Is cx w → a.eval cx.σ = w := by
  cases v <;> simp only [toAtom, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl⟩ := e; exact ⟨b.le_refl, fun _ _ _ _ h => h.symm⟩
  · obtain ⟨rfl, rfl⟩ := e; exact ⟨b.le_refl, fun _ _ _ _ h => h.symm⟩
  · rename_i l
    have e1 : a = (emitCat l b).1 := by rw [e]
    have e2 : b' = (emitCat l b).2 := by rw [e]
    subst e1 e2
    exact ⟨emitCat_le .., fun _ _ _ k h => (emitCat_sound k).trans h.symm⟩
  · obtain ⟨rfl, rfl⟩ := e
    exact ⟨emitOp_le .., fun _ _ _ k h => (emitOp_sound k).trans h.symm⟩

theorem toAtoms_sound {vs : List SV} {b b' : Bld} {l} (e : toAtoms vs b = some (l, b')) :
    b.le b' ∧ l.length = vs.length ∧ ∀ F (cx : Ctx), b'.Holds F cx.σ →
      ∀ i w, (vs.getD i (.c 0)).Is cx w → (l.getD i (.c 0)).eval cx.σ = w := by
  induction vs generalizing b l with
  | nil => cases e; exact ⟨Bld.le_refl _, rfl, fun _ _ _ _ _ h => h.symm⟩
  | cons v r ih =>
    simp only [toAtoms] at e
    split at e
    · cases e
    rename_i a b1 e1
    split at e
    · cases e
    rename_i l1 b2 e2
    cases e
    have h1 := toAtom_sound e1
    have h2 := ih e2
    refine ⟨Bld.le_trans h1.1 h2.1, by simp [h2.2.1], fun F cx k i w h => ?_⟩
    cases i with
    | zero => exact h1.2 F cx w (k.mono h2.1) h
    | succ i => exact h2.2.2 F cx k i w h

theorem slices_sound {v : SV} {b b' : Bld} {l} (e : v.slices b = some (l, b')) :
    b.le b' ∧ ∀ F (cx : Ctx) w, b'.Holds F cx.σ → v.Is cx w → catEval cx.σ l = w := by
  cases v <;> simp only [SV.slices, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl⟩ := e
  · exact ⟨b.le_refl, fun _ _ _ _ h => (catEval_whole _).trans h.symm⟩
  · exact ⟨b.le_refl, fun _ _ _ _ h => (catEval_whole _).trans h.symm⟩
  · exact ⟨b.le_refl, fun _ _ _ _ h => h.symm⟩
  · rename_i o _ _ _
    refine ⟨emitOp_le .., fun _ _ _ k h => ?_⟩
    cases e : o.isLazy
    · exact (catEval_whole _).trans ((emitOp_sound k).trans h.symm)
    · exact (flag_bit e (emitOp_sound k)).trans ((emitOp_sound k).trans h.symm)

theorem arg_sound {v : SV} {n : Nat} {b b' : Bld} {l} (e : arg v n b = some (l, b')) :
    b.le b' ∧ ∀ F (cx : Ctx) w, b'.Holds F cx.σ → v.Is cx w → (catEval cx.σ l).toNat % 2 ^ n = w.toNat % 2 ^ n := by
  simp only [arg, kif_eq, beq_eq] at e
  by_cases h0 : n = 0
  · subst h0
    cases e
    exact ⟨b.le_refl, fun _ _ _ _ _ => by simp [Nat.mod_one]⟩
  · simp only [h0, decide_false, Bool.cond_false] at e
    split at e
    · cases e
    rename_i l1 b1 e1
    cases e
    have h := slices_sound e1
    exact ⟨h.1, fun F cx w k hv => by rw [low_sound, h.2 F cx w k hv]⟩

theorem mkData_le (o : Op) (x y z : List Slice) (b : Bld) : b.le (mkData o x y z b).2 := by
  unfold mkData
  split
  · exact b.le_refl
  · split
    · exact b.le_refl
    · rename_i o' _ _ _ _
      cases o'.isLazy
      · exact emitOp_le ..
      · exact b.le_refl

theorem mkData_sound {F} {cx : Ctx} {o : Op} {x y z : List Slice} {b : Bld} (h : (mkData o x y z b).2.Holds F cx.σ) :
    (mkData o x y z b).1.Is cx (o.eval (catEval cx.σ x) (catEval cx.σ y) (catEval cx.σ z)) := by
  revert h
  unfold mkData
  split
  · rename_i hx hy hz
    intro _
    rw [const?_sound hx, const?_sound hy, const?_sound hz]; rfl
  · rw [← simp_sound]
    split
    · rename_i l e
      intro _
      rw [e]; exact ofSlices_sound cx l
    · rename_i o' _ _ _ e
      rw [e]
      cases o'.isLazy
      · exact fun h => (emitOp_sound h).symm
      · exact fun _ => rfl

theorem mkMove_sound {k : Aligns} {o : Op} {x y z : SV} {cx : Ctx} {u v w : W} (hk : k.Ok cx.β)
    (hx : x.Is cx u) (hy : y.Is cx v) (hz : z.Is cx w) : (mkMove k o x y z).Is cx (o.eval u v w) := by
  have h := mkPtr_sound (o := o) hk hx hy hz
  have rot : u.rotateLeft 0 = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  unfold mkMove
  split
  iterate 7
    refine is_bif2 (fun e => ?_) h
    cases (hy : v = _)
    cases toNat_zero e
    simpa [Op.eval, rot] using hx
  iterate 3
    refine is_bif2 (fun e => ?_) h
    cases (hx : u = _)
    cases toNat_zero e
    simpa [Op.eval] using hy
  exact h

theorem mkGen_le (k : Aligns) (o : Op) (x y z : SV) (b : Bld) : b.le (mkGen k o x y z b).2 := by
  unfold mkGen
  split
  · exact b.le_refl
  rename_i e1
  split
  · exact (arg_sound e1).1
  rename_i e2
  have h2 := Bld.le_trans (arg_sound e1).1 (arg_sound e2).1
  split
  · exact h2
  rename_i e3
  exact Bld.le_trans h2 (Bld.le_trans (arg_sound e3).1 (mkData_le ..))

theorem mkGen_sound {k : Aligns} {o : Op} {x y z : SV} {b : Bld} {F} {cx : Ctx} {u v w : W}
    (hk : k.Ok cx.β) (h : (mkGen k o x y z b).2.Holds F cx.σ) (hx : x.Is cx u) (hy : y.Is cx v) (hz : z.Is cx w) :
    (mkGen k o x y z b).1.Is cx (o.eval u v w) := by
  revert h
  unfold mkGen
  split
  · exact fun _ => mkMove_sound hk hx hy hz
  rename_i e1
  split
  · exact fun _ => mkMove_sound hk hx hy hz
  rename_i e2
  split
  · exact fun _ => mkMove_sound hk hx hy hz
  rename_i e3
  intro h
  have h3 := h.mono (mkData_le ..)
  have h2 := h3.mono (arg_sound e3).1
  have h1 := h2.mono (arg_sound e2).1
  rw [← Op.reads_sound ((arg_sound e1).2 F cx u h1 hx) ((arg_sound e2).2 F cx v h2 hy) ((arg_sound e3).2 F cx w h3 hz)]
  exact mkData_sound h

/-- `r` extends `b` and its value is `o` of the values of `x`, `y`, `z`. -/
def Good (k : Aligns) (o : Op) (x y z : SV) (b : Bld) (r : SV × Bld) : Prop :=
  b.le r.2 ∧ ∀ F (cx : Ctx) u v w, k.Ok cx.β → r.2.Holds F cx.σ → x.Is cx u → y.Is cx v → z.Is cx w →
    r.1.Is cx (o.eval u v w)

section
variable {k : Aligns} {o : Op} {x y z : SV} {b : Bld}

theorem Good.gen : Good k o x y z b (mkGen k o x y z b) :=
  ⟨mkGen_le .., fun _ _ _ _ _ hk h hx hy hz => mkGen_sound hk h hx hy hz⟩

theorem Good.pure {r : SV} (h : ∀ (cx : Ctx) u v w, x.Is cx u → y.Is cx v → z.Is cx w → r.Is cx (o.eval u v w)) :
    Good k o x y z b (r, b) := ⟨b.le_refl, fun _ cx u v w _ _ => h cx u v w⟩

theorem Good.kif {c : Bool} {r r' : SV × Bld} (h : c = true → Good k o x y z b r) (h' : c = false → Good k o x y z b r') :
    Good k o x y z b (kif c then r else r') := by
  cases c
  · exact h' rfl
  · exact h rfl

theorem Good.node {b' : Bld} {o' : Op} {p q r : Atom} (hb : b.le b')
    (h : ∀ F (cx : Ctx) u v w, b'.Holds F cx.σ → x.Is cx u → y.Is cx v → z.Is cx w →
      o.eval u v w = o'.eval (p.eval cx.σ) (q.eval cx.σ) (r.eval cx.σ)) :
    Good k o x y z b (nodeV (.op o' p q r) b') :=
  ⟨Bld.le_trans hb (Bld.node_le ..), fun F cx u v w _ hh hx hy hz =>
    (h F cx u v w (hh.mono (Bld.node_le ..)) hx hy hz).trans (Bld.node_sat hh).symm⟩

theorem Good.nodeC {b' : Bld} {o' : Op} {i j : Nat} {r : Atom} (hc : o'.comm = true) (hb : b.le b')
    (h : ∀ F (cx : Ctx) u v w, b'.Holds F cx.σ → x.Is cx u → y.Is cx v → z.Is cx w →
      o.eval u v w = o'.eval (cx.σ i) (cx.σ j) (r.eval cx.σ)) :
    Good k o x y z b (nodeC o' i j r b') :=
  Good.kif (fun _ => Good.node hb fun F cx u v w hh hx hy hz =>
    (h F cx u v w hh hx hy hz).trans (Op.comm_sound hc ..)) fun _ => Good.node hb h

theorem nodeOf_sound {v : SV} {n : Nat} {b' : Bld} {i} (e : nodeOf v n b = some (i, b')) :
    b.le b' ∧ ∀ F (cx : Ctx) w, b'.Holds F cx.σ → v.Is cx w → w.toNat % 2 ^ n = (cx.σ i).toNat % 2 ^ n := by
  unfold nodeOf at e
  split at e
  · cases e; exact ⟨b.le_refl, fun _ _ _ _ h => by rw [(h : _ = _)]⟩
  · rename_i l
    split at e
    · rename_i e1
      cases e
      have h1 := emitCat_le (low l n) b
      have h2 := fun F σ => emitCat_sound (F := F) (σ := σ) (l := low l n) (b := b)
      rw [e1] at h1 h2
      exact ⟨h1, fun F cx w hh h => by rw [(h : _ = _), ← low_sound, ← h2 F _ hh]; rfl⟩
    · cases e
  · cases e

theorem Good.onNodes {n : Nat} {f : Nat → Nat → Bld → SV × Bld} {g : Unit → SV × Bld} (hg : Good k o x y z b (g ()))
    (hf : ∀ i j b', b.le b' → (∀ F (cx : Ctx) u v, b'.Holds F cx.σ → x.Is cx u → y.Is cx v →
      u.toNat % 2 ^ n = (cx.σ i).toNat % 2 ^ n ∧ v.toNat % 2 ^ n = (cx.σ j).toNat % 2 ^ n) → Good k o x y z b (f i j b')) :
    Good k o x y z b (onNodes x y n b f g) := by
  unfold Sym.onNodes
  split
  · exact hg
  rename_i e1
  split
  · exact hg
  rename_i e2
  have h1 := nodeOf_sound e1
  have h2 := nodeOf_sound e2
  exact hf _ _ _ (Bld.le_trans h1.1 h2.1) fun F cx u v hh hx hy =>
    ⟨h1.2 F cx u (hh.mono h2.1) hx, h2.2 F cx v hh hy⟩

theorem Good.comm {n : Nat} (hc : o.comm = true) (hr : o.reads = (n, n, 0)) : Good k o x y z b (mkComm k o n x y z b) :=
  Good.onNodes Good.gen fun _ _ _ hb h => Good.nodeC hc hb fun F cx u v w hh hx hy _ =>
    Op.reads_sound (by rw [hr]; exact (h F cx u v hh hx hy).1) (by rw [hr]; exact (h F cx u v hh hx hy).2)
      (by rw [hr]; simp [Nat.mod_one])

theorem Good.slices {l : List Slice}
    (h : ∀ (cx : Ctx) u v w, x.Is cx u → y.Is cx v → z.Is cx w → catEval cx.σ l = o.eval u v w) :
    Good k o x y z b (ofSlices l, b) :=
  Good.pure fun cx u v w hx hy hz => h cx u v w hx hy hz ▸ ofSlices_sound cx l

/-- Replace the words by what the hypotheses say they are. -/
local macro "vals" : tactic => `(tactic| (intros; simp only [SV.Is] at *; subst_vars))

theorem Good.add : Good k .add x y z b (mkAdd k x y z b) := by
  unfold mkAdd
  split
  · exact Good.pure (by vals; exact BitVec.add_assoc ..)
  · exact Good.pure (by vals; rfl)
  · exact Good.kif (fun e => Good.pure (by cases toNat_zero e; vals; simp [Op.eval]))
      fun _ => Good.node b.le_refl (by vals; rfl)
  · exact Good.kif (fun e => Good.pure (by cases toNat_zero e; vals; simp [Op.eval]))
      fun _ => Good.node b.le_refl (by vals; exact BitVec.add_comm ..)
  · split
    · exact Good.slices (by vals; exact beside_add ‹_›)
    · exact Good.comm rfl rfl
  · exact Good.comm rfl rfl

theorem Good.sub : Good k .sub x y z b (mkSub k x y z b) := by
  unfold mkSub
  split
  · exact Good.pure (by vals; simp only [Op.eval, BitVec.sub_eq_add_neg, BitVec.add_assoc])
  · exact Good.pure (by vals; rfl)
  · exact Good.kif (fun e => Good.pure (by cases toNat_zero e; vals; simp [Op.eval]))
      fun _ => Good.node b.le_refl (by vals; rfl)
  · exact Good.node b.le_refl (by vals; rfl)
  · refine Good.onNodes Good.gen fun i j b' hb h => Good.kif (fun e => ⟨hb, fun F cx u v w _ hh hx hy _ => ?_⟩)
      fun _ => Good.node hb fun F cx u v w hh hx hy _ => ?_
    · have := h F cx u v hh hx hy
      rw [eq_of_mod64 this.1, eq_of_mod64 this.2, Nat.eq_of_beq_eq_true e]
      simp [SV.Is, Op.eval]
    · have := h F cx u v hh hx hy
      rw [eq_of_mod64 this.1, eq_of_mod64 this.2]; rfl

theorem Good.adc : Good k .adc x y z b (mkAdc k x y z b) := by
  unfold mkAdc
  split
  · exact Good.nodeC rfl (emitOp_le ..) fun F cx _ _ _ hh => by
      have := emitOp_sound hh
      vals; rw [← this]; rfl
  · exact Good.node (emitOp_le ..) fun F cx _ _ _ hh => by
      have := emitOp_sound hh
      vals; rw [← this]; rfl
  · exact Good.kif (fun e => Good.nodeC rfl b.le_refl (by cases toNat_zero e; vals; simp [Op.eval])) fun _ => Good.gen
  · exact Good.gen

theorem Good.sbb : Good k .sbb x y z b (mkSbb k x y z b) := by
  unfold mkSbb
  split
  · exact Good.kif (fun _ => Good.gen) fun _ => Good.node (emitOp_le ..) fun F cx _ _ _ hh => by
      have := emitOp_sound hh
      vals; rw [← this]; rfl
  · exact Good.gen

theorem Good.flag : Good k o x y z b (mkFlag k o x y z b) := by
  unfold mkFlag
  split
  · exact Good.kif (fun _ => Good.gen) fun _ => Good.kif
      (fun e => Good.pure (by cases toNat_zero e; vals; simp [Atom.eval])) fun _ => Good.gen
  · exact Good.kif (fun _ => Good.gen) fun _ => ⟨emitOp_le .., fun F cx _ _ _ _ hh => by
      have := emitOp_sound hh
      vals; simp only [catEval_whole, Atom.eval, this]⟩
  · exact Good.gen

theorem Good.eqz : Good k .eqz x y z b (mkEqz k x y z b) := by
  unfold mkEqz
  split
  · exact Good.pure (by vals; simp only [catEval_whole]; rfl)
  · exact Good.gen

theorem andMask_sound {σ l v lo len} (h : mask? v = some (lo, len)) :
    catEval σ (zeros lo :: extS l lo len) = catEval σ l &&& v := by
  apply catEval_ext
  intro i hi
  rw [bit_zeros, bit_extS _ _ _ _ (by omega), BitVec.getLsbD_and, mask_bit h]
  by_cases h1 : lo ≤ i
  · rw [show lo + (i - lo) = i by omega, Bool.and_comm (BitVec.getLsbD ..)]
    simp only [h1, decide_true, Bool.true_and, true_and]
    congr 1; simp; omega
  · simp [h1]

theorem Good.andMask {l v g} (hg : Good k .and x y z b (g ()))
    (h : ∀ (cx : Ctx) u t, x.Is cx u → y.Is cx t → u &&& t = catEval cx.σ l &&& v) :
    Good k .and x y z b (andMask l v b g) := by
  unfold Sym.andMask
  split
  · exact Good.slices fun cx u t _ hx hy _ => (andMask_sound ‹_›).trans (h cx u t hx hy).symm
  · exact hg

theorem Good.and : Good k .and x y z b (mkAnd k x y z b) := by
  unfold mkAnd
  split
  · exact Good.andMask Good.gen (by vals; rw [catEval_whole]; rfl)
  · exact Good.andMask Good.gen (by vals; rw [catEval_whole]; exact BitVec.and_comm ..)
  · exact Good.andMask Good.gen (by vals; rfl)
  · exact Good.andMask Good.gen (by vals; exact BitVec.and_comm ..)
  · exact Good.kif (fun e => Good.pure (by cases Nat.eq_of_beq_eq_true e; vals; simp [Op.eval]))
      fun _ => Good.nodeC rfl b.le_refl (by vals; rfl)
  · exact Good.gen

theorem Good.or : Good k .or x y z b (mkOr k x y z b) := by
  unfold mkOr
  split
  · split
    · exact Good.slices (by vals; exact beside_or ‹_›)
    · exact Good.gen
  · exact Good.kif (fun e => Good.pure (by cases Nat.eq_of_beq_eq_true e; vals; simp [Op.eval]))
      fun _ => Good.nodeC rfl b.le_refl (by vals; rfl)
  · exact Good.kif (fun e => Good.pure fun cx u v w hx hy _ => by
      cases toNat_zero e; cases (hx : u = _); simpa [Op.eval] using hy) fun _ => Good.gen
  · exact Good.kif (fun e => Good.pure fun cx u v w hx hy _ => by
      cases toNat_zero e; cases (hy : v = _); simpa [Op.eval] using hx) fun _ => Good.gen
  · exact Good.gen

theorem Good.xor : Good k .xor x y z b (mkXor k x y z b) := by
  unfold mkXor
  split
  · exact Good.kif (fun e => Good.pure (by cases Nat.eq_of_beq_eq_true e; vals; simp [Op.eval]))
      fun _ => Good.nodeC rfl b.le_refl (by vals; rfl)
  · exact Good.pure (by vals; rfl)
  · exact Good.gen

theorem simp_val {σ o x y z l} (h : simp o x y z = .val l) :
    catEval σ l = o.eval (catEval σ x) (catEval σ y) (catEval σ z) := by
  rw [← simp_sound, h]; rfl

theorem shr_bit (a v w : W) (i : Nat) : (Op.eval .shr a v w).getLsbD i = a.getLsbD (v.toNat + i) := by
  simp only [Op.eval]
  split
  · simp
  · simp [BitVec.getLsbD_of_ge a (v.toNat + i) (by omega)]

theorem Good.shr : Good k .shr x y z b (mkShr k x y z b) := by
  unfold mkShr
  split
  · refine Good.slices ?_
    vals
    refine catEval_ext fun i hi => ?_
    simp only [shr_bit, bit, Atom.eval, Nat.sub_eq]
    split
    · rfl
    · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
  · refine Good.slices ?_
    vals
    exact catEval_ext fun i hi => by rw [shr_bit, bit_extS _ _ _ _ hi, decide_eq_true hi, Bool.true_and]
  · exact Good.gen

theorem Good.shl : Good k .shl x y z b (mkShl k x y z b) := by
  unfold mkShl
  split
  · rename_i i v
    refine Good.kif (fun e => Good.slices ?_) fun e => Good.pure ?_
    · intro cx u t w hx hy _
      obtain rfl : u = cx.σ i := hx
      obtain rfl : v = t := Eq.symm hy
      rw [blt_eq, decide_eq_true_eq] at e
      have := shlS_sound (σ := cx.σ) (whole (.n i)) v.toNat
      rw [catEval_whole, shlS, whole, fit_cons, @Nat.ble_eq_true_of_le (Nat.sub 64 v.toNat) _ (Nat.sub_le 64 v.toNat)] at this
      simp only [Op.eval, e, ite_true]
      exact this
    · vals
      rw [blt_eq, decide_eq_false_iff_not] at e
      simp [Op.eval, e]
  · refine Good.kif (fun e => Good.slices ?_) fun e => Good.pure ?_
    · vals
      rw [blt_eq, decide_eq_true_eq] at e
      simp only [Op.eval, e, ite_true, shlS_sound]
    · vals
      rw [blt_eq, decide_eq_false_iff_not] at e
      simp [Op.eval, e]
  · exact Good.gen

theorem Good.ext {lo len : Nat} : Good k (.ext lo len) x y z b (mkExt k lo len x y z b) := by
  unfold mkExt
  split
  · exact Good.slices (by vals; rw [simp_val (o := .ext lo len) (y := []) (z := []) rfl, catEval_whole]; rfl)
  · exact Good.slices (by vals; rw [simp_val (o := .ext lo len) (y := []) (z := []) rfl]; rfl)
  · exact Good.pure (by vals; rfl)
  · exact Good.gen

theorem Good.mux : Good k .mux x y z b (mkMux k x y z b) := by
  unfold mkMux
  split
  · refine Good.kif (fun e => Good.pure fun cx u v w hx hy hz => ?_) fun e => Good.pure fun cx u v w hx hy hz => ?_
    · cases toNat_zero e; cases (hx : u = _); exact hz
    · have : u ≠ 0#64 := by rintro rfl; cases (hx : 0#64 = _); cases e
      simpa [Op.eval, this] using hy
  · rename_i a _ _
    refine ⟨mkGen_le .., fun F cx u v w hk h hx hy hz => ?_⟩
    have h1 := mkGen_sound (u := catEval cx.σ a) hk h rfl hz hy
    have h2 : Op.eval .mux u v w = Op.eval .mux (catEval cx.σ a) w v := by
      rw [(hx : u = _)]
      by_cases e : catEval cx.σ a = 0 <;> simp [Op.eval, W.ofBool, e]
    rwa [h2]
  · exact Good.gen

theorem Good.ltu : Good k .ltu x y z b (mkLtu k x y z b) := by
  unfold mkLtu
  split
  · rename_i s c d v
    refine Good.kif (fun e => Good.pure fun cx u t w hx hy _ => ?_) fun _ => Good.gen
    simp only [oneBitLtu, Bool.and_eq_true, Nat.beq_eq] at e
    obtain ⟨⟨hl, hv⟩, hc⟩ := e
    split at hc
    · rename_i u' hu
      rw [Nat.beq_eq] at hc
      have hce := const?_sound (σ := cx.σ) hu
      have hs := ofSlices_sound cx [s]
      cases (hx : u = _)
      cases (hy : t = _)
      have two : (catEval cx.σ [s]).toNat < 2 := by
        simp only [catEval, catNat, hl, Nat.pow_one, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
        omega
      have key : Op.eval .ltu (Op.eval .ltu (catEval cx.σ [s]) (catEval cx.σ c) (catEval cx.σ d)) v w = catEval cx.σ [s] := by
        apply BitVec.eq_of_toNat_eq
        simp only [Op.eval, hce, W.ofBool]
        rcases Nat.lt_or_ge (catEval cx.σ [s]).toNat 1 with h1 | h1
        · simp [h1, hc, hv]; omega
        · have : ¬ (catEval cx.σ [s]).toNat < 1 := by omega
          simp [this, hc, hv]; omega
      rw [key]; exact hs
    · cases hc
  · exact Good.gen

theorem Good.mkOp : Good k o x y z b (mkOp k o x y z b) := by
  rw [mkOp_eq]
  split
  · exact Good.add
  · exact Good.sub
  iterate 7 exact Good.comm rfl rfl
  · exact Good.adc
  · exact Good.sbb
  iterate 4 exact Good.flag
  · exact Good.eqz
  · exact Good.and
  · exact Good.or
  · exact Good.xor
  · exact Good.shr
  · exact Good.shl
  · exact Good.ext
  · exact Good.mux
  · exact Good.ltu
  · exact Good.gen

end

theorem mkOp_le (k : Aligns) (o : Op) (x y z : SV) (b : Bld) : b.le (mkOp k o x y z b).2 := Good.mkOp.1

/-- Applying an operation to symbolic values (with all simplifications) gives a value that describes the result of the operation on the words. -/
theorem mkOp_sound {k : Aligns} {o : Op} {x y z : SV} {b : Bld} {F} {cx : Ctx} {u v w : W}
    (hk : k.Ok cx.β) (h : (mkOp k o x y z b).2.Holds F cx.σ) (hx : x.Is cx u) (hy : y.Is cx v) (hz : z.Is cx w) :
    (mkOp k o x y z b).1.Is cx (o.eval u v w) := Good.mkOp.2 F cx u v w hk h hx hy hz

theorem mkSel_le (idx : SV) (alts : List SV) (b : Bld) : b.le (mkSel idx alts b).2 := by
  unfold mkSel
  split
  · exact b.le_refl
  split
  · exact b.le_refl
  rename_i e1
  split
  · exact (toAtom_sound e1).1
  rename_i e2
  exact Bld.le_trans (toAtom_sound e1).1 (Bld.le_trans (toAtoms_sound e2).1 (Bld.node_le ..))

theorem mkSel_sound {idx : SV} {alts : List SV} {b : Bld} {F} {cx : Ctx} {u : W} {f : Nat → W}
    (h : (mkSel idx alts b).2.Holds F cx.σ) (hi : idx.Is cx u) (ha : ∀ i, (alts.getD i (.c 0)).Is cx (f i)) :
    (mkSel idx alts b).1.Is cx (f u.toNat) := by
  revert h
  unfold mkSel
  split
  · intro _
    cases (hi : u = _)
    exact ha _
  split
  · exact fun _ => trivial
  rename_i e1
  split
  · exact fun _ => trivial
  rename_i e2
  intro h
  have h2 := h.mono (Bld.node_le ..)
  have h1 := h2.mono (toAtoms_sound e2).1
  have h3 := Bld.node_sat h
  simp only [Stmt.Sat] at h3
  rw [(toAtom_sound e1).2 F cx u h1 hi, (toAtoms_sound e2).2.2 F cx h2 _ _ (ha _)] at h3
  exact h3.symm

end Isa.Sym
