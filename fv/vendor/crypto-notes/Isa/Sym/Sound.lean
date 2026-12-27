import Isa.Sym.StepSound
import Isa.Sym.CodeBases
/-!
# Soundness of the symbolic executor
-/
namespace Isa.Sym
open Core X86

/-- The nodes below `k` and the moved inputs are the words of `x`. -/
structure Ctx.Inputs (cx : Ctx) (k : Nat) (x : List W) : Prop where
  arg : ∀ i, i < k → cx.σ i = x.getD i 0
  pass : ∀ i, cx.π i = x.getD i 0

theorem catEval_low (σ : Nat → W) (i : Nat) (v : W) (len : Nat) :
    catEval σ [⟨.n i, 0, 16⟩, ⟨.c v, 0, len⟩] = lowWith (σ i) (v.ext 0 len) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [catEval_bit, bit, lowWith, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W.ext_bit, Atom.eval]
  by_cases h : k < 16
  · simp [h, hk]
  · have : k - 16 < 64 := by omega
    by_cases h2 : k - 16 < len <;> simp [h, hk, this, h2]

theorem lowWith_ext (w hi : W) : lowWith w (hi.ext 0 48) = lowWith w hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lowWith, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W.ext_bit]
  have h1 : k - 16 < 64 := by omega
  have h2 : k - 16 < 48 := by omega
  simp [h1, h2]

theorem preVal_sound {cx : Ctx} {k x v w u} (I : cx.Inputs k x) (e : preVal k v = some w)
    (h : v.Is cx.env cx.β x [] u) : w.Is cx u := by
  cases v with
  | inp i =>
    cases e
    split
    · rename_i c; exact h.trans (I.arg i c).symm
    · exact h.trans (I.pass i).symm
  | c _ | ptr _ _ | code _ => cases e; exact h
  | out _ | any => cases e
  | low i hi =>
    simp only [preVal] at e
    split at e
    · rename_i c
      cases e
      have := ofSlices_sound cx [⟨.n i, 0, 16⟩, ⟨.c hi, 0, 48⟩]
      rwa [catEval_low, lowWith_ext, I.arg i c, ← show u = _ from h] at this
    · cases e

theorem toVal_sound {cx : Ctx} {k x y v u} (I : cx.Inputs k x) (h : v.Is cx u) :
    (toVal k v).Is cx.env cx.β x y u := by
  cases v with
  | n i =>
    simp only [toVal]
    split
    · rename_i c; exact h.trans (I.arg i c)
    · trivial
  | pass i => exact h.trans (I.pass i)
  | c _ | p _ _ | code _ => exact h
  | lazy _ _ _ _ | poison | cp _ _ => trivial
  | cat l =>
    unfold toVal
    split
    case h_6 i e =>
      cases e
      split
      · rename_i c
        have : catEval cx.σ [⟨.n i, 0, 16⟩] = catEval cx.σ [⟨.n i, 0, 16⟩, ⟨.c 0, 0, 48⟩] := by
          simp [catEval, catNat, Atom.eval]
        show u = _
        rw [show u = _ from h, this, catEval_low, lowWith_ext, I.arg i c]
      · trivial
    case h_7 i v len e =>
      cases e
      split
      · rename_i c
        show u = _
        rw [show u = _ from h, catEval_low, I.arg i c]
      · trivial
    all_goals first | trivial | (rename_i e; cases e)

theorem initPre_sound {cx : Ctx} {k x rs} {s : State} (I : cx.Inputs k x) :
    ∀ {l : List (Place × Val)} {regs m regs' m'}, initPre k l regs m = some (regs', m') →
      (∀ e ∈ l, Place.Is cx.env cx.β rs x [] s e) → RegRel cx s.reg regs s.reg → SMem.Rel cx rs s.mem m s.mem →
      RegRel cx s.reg regs' s.reg ∧ SMem.Rel cx rs s.mem m' s.mem
  | [], _, _, _, _, e, _, R, M => by cases e; exact ⟨R, M⟩
  | (pl, v) :: t, regs, m, regs', m', e, h, R, M => by
    simp only [initPre] at e
    split at e
    · cases e
    rename_i w ew
    have h0 := h _ (List.mem_cons_self ..)
    have ht : ∀ e ∈ t, Place.Is cx.env cx.β rs x [] s e := fun e he => h e (List.mem_cons_of_mem _ he)
    cases pl with
    | reg l =>
      simp only [] at e
      split at e
      · rename_i hl
        have R' := R.set hl (preVal_sound I ew h0)
        have : (fun z => if z = l then s.reg l else s.reg z) = s.reg := by
          funext z; split
          · rename_i c; rw [c]
          · rfl
        rw [this] at R'
        exact initPre_sound I e ht R' M
      · cases e
    | cell b j =>
      obtain ⟨u, h1, h2⟩ := h0
      exact initPre_sound I e ht R (SMem.setCell_sound M (preVal_sound I ew h1) h2)

theorem place_is {cx : Ctx} {g s0 S s pl v val x y} (R : St.Rel cx g s0 S s) (e : valueAt S pl = some v)
    (h : ∀ w, v.Is cx w → Val.Is cx.env cx.β x y val w) : Place.Is cx.env cx.β g.rs x y s (pl, val) := by
  cases pl with
  | reg l => exact h _ (R.regs.some l v e).1
  | cell b k =>
    obtain ⟨w, h1, h2⟩ := R.mem.cells b k v e
    exact ⟨w, h w h1, h2⟩

theorem outAtoms_sound {S : St} : ∀ {l : List Place} {B as B'}, outAtoms S l B = some (as, B') →
    Bld.le B B' ∧ ∀ F (cx : Ctx) j, B'.Holds F cx.σ → ∀ e ∈ numberOuts j l, ∃ k v, e.2 = .out (j + k) ∧
      valueAt S e.1 = some v ∧ ∀ w, v.Is cx w → w = (as.map (·.eval cx.σ)).getD k 0
  | [], _, _, _, e => by cases e; exact ⟨Bld.le_refl _, fun _ _ _ _ _ h => nomatch h⟩
  | pl :: t, B, as, B', e => by
    simp only [outAtoms] at e
    split at e
    · cases e
    rename_i v ev
    split at e
    · cases e
    rename_i a B1 ea
    split at e
    · cases e
    rename_i as' B2 er
    cases e
    obtain ⟨l1, s1⟩ := toAtom_sound ea
    obtain ⟨l2, s2⟩ := outAtoms_sound er
    refine ⟨Bld.le_trans l1 l2, fun F cx j H e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, v, rfl, ev, fun w hw => (s1 F cx w (l2.2 _ _ H) hw).symm⟩
    · obtain ⟨k, v', h1, h2, h3⟩ := s2 F cx (j + 1) H e he
      exact ⟨k + 1, v', by rw [h1, Nat.add_assoc, Nat.add_comm 1], h2, h3⟩

theorem numberOuts_mem : ∀ {l : List Place} {pl} (j : Nat), pl ∈ l → ∃ v, (pl, v) ∈ numberOuts j l
  | a :: t, pl, j, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self ..⟩
    · obtain ⟨v, hv⟩ := numberOuts_mem (j + 1) h
      exact ⟨v, List.mem_cons_of_mem _ hv⟩

theorem restPost_spec {k S hide outs} : ∀ {l : List Place} {e}, e ∈ restPost k S hide outs l →
    ∃ v, valueAt S e.1 = some v ∧ e.2 = if hide e.1 v then .any else toVal k v
  | [], _, h => nomatch h
  | pl :: t, e, h => by
    simp only [restPost] at h
    split at h
    · exact restPost_spec h
    · split at h
      · exact restPost_spec h
      · rename_i v ev
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨v, ev, rfl⟩
        · exact restPost_spec h

theorem restPost_mem {k S hide outs pl v} (hv : valueAt S pl = some v) (ho : ¬ outs.get pl.key = some pl) :
    ∀ {l : List Place}, pl ∈ l → (pl, if hide pl v then .any else toVal k v) ∈ restPost k S hide outs l
  | a :: t, h => by
    simp only [restPost]
    rcases List.mem_cons.1 h with rfl | h
    · rw [ite_eq_right ho, hv]; exact List.mem_cons_self ..
    · have := restPost_mem (k := k) (hide := hide) hv ho h
      split
      · exact this
      · split
        · exact this
        · exact List.mem_cons_of_mem _ this

theorem placeTrie_mem : ∀ {l : List Place} {k pl}, (placeTrie l).get k = some pl → pl ∈ l
  | [], _, _, h => by simp [placeTrie] at h
  | a :: t, k, pl, h => by
    simp only [placeTrie, Trie.get_set] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (placeTrie_mem h)

theorem post_covers {k S hide outs pl v} (hv : valueAt S pl = some v) (h : pl ∈ touched S) :
    ∃ val, (pl, val) ∈ numberOuts 0 outs ++ restPost k S hide (placeTrie outs) (touched S) := by
  by_cases ho : (placeTrie outs).get pl.key = some pl
  · obtain ⟨val, h⟩ := numberOuts_mem 0 (placeTrie_mem ho)
    exact ⟨val, List.mem_append_left _ h⟩
  · exact ⟨_, List.mem_append_right _ (restPost_mem hv ho h)⟩

theorem usesTrie_get : ∀ {l : List Use} {i k}, (usesTrie l).get i = some k → ∀ u ∈ k, u ∈ l
  | [], _, _, h, _, _ => by simp [usesTrie] at h
  | a :: t, i, k, h, u, hu => by
    simp only [usesTrie, Trie.get_set] at h
    split at h
    · cases h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact List.mem_cons_self ..
      · cases e : (usesTrie t).get a.c.entry with
        | none => rw [e] at hu; cases hu
        | some k => rw [e] at hu; exact List.mem_cons_of_mem _ (usesTrie_get e u hu)
    · exact List.mem_cons_of_mem _ (usesTrie_get h u hu)

/-- What an accepted job went through. -/
theorem check_parts {p : Program} {j : Job} {c : Contract} {fn : Fn} (h : check0 p j = some (c, fn)) :
    ∃ hide regs m S outs B, j.regions.all (fun r => Nat.ble p.data.length r.base) = true ∧
      initPre j.nArg j.pre Trie.empty (SMem.init p.data) = some (regs, m) ∧
      (∃ G G', runG (j.cfg p) j.steps ⟨regs, m, .code j.entry, Bld.init j.nArg j.want, [], j.path⟩ G = some (S, G')) ∧
      outAtoms S j.outs S.B = some (outs, B) ∧ wfBody j.nArg B.body = true ∧ j.pub.all (· < j.nArg) = true ∧
      S.leaks.all (Atom.isPub (pubNodes j.nArg j.pub B.body)) = true ∧
      c = ⟨j.entry, j.regions, j.aligns, j.pre, numberOuts 0 j.outs ++ restPost j.nArg S hide (placeTrie j.outs) (touched S),
        toVal j.nArg S.rip, j.pub⟩ ∧ fn = ⟨j.nArg, B.body, outs⟩ := by
  unfold check0 at h
  split at h
  case isFalse => cases h
  rename_i h0
  split at h
  · cases h
  rename_i S0 e0
  split at h
  · cases h
  rename_i x e1
  obtain ⟨S, G⟩ := x
  replace h : j.finish S (G.hide S) = some (c, fn) := by
    unfold Job.finishG at h
    split at h
    · rename_i r e
      split at h
      · cases h; exact e
      · cases h
    · cases h
  unfold Job.init at e0
  split at e0
  · cases e0
  rename_i regs m ei
  cases e0
  unfold Job.finish at h
  split at h
  · cases h
  rename_i outs B eo
  simp only [] at h
  split at h
  case isFalse => cases h
  rename_i k
  simp only [Bool.and_eq_true] at k
  cases h
  exact ⟨_, regs, m, S, outs, B, h0, ei, ⟨_, _, e1⟩, eo, k.1.1, k.1.2, k.2, rfl, rfl⟩

theorem check_small {p : Program} {j : Job} {c : Contract} {fn : Fn} (h : check p j = some (c, fn)) :
    check0 p j = some (c, fn) ∧ small p c = true := by
  unfold check at h
  split at h
  · rename_i r e
    split at h
    · rename_i k; cases h; exact ⟨e, (Bool.and_eq_true_iff.1 k).1⟩
    · cases h
  · cases h

theorem check_wellFormed {p : Program} {j : Job} {c : Contract} {fn : Fn} (h : check p j = some (c, fn)) :
    c.wellFormed p = true := by
  unfold check at h
  split at h
  · split at h
    · rename_i k; cases h; exact (Bool.and_eq_true_iff.1 k).2
    · cases h
  · cases h

theorem check_wf {p : Program} {j : Job} {c : Contract} {fn : Fn} (h : check p j = some (c, fn)) :
    wfBody fn.nIn fn.body = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, w, _, _, _, rfl⟩ := check_parts (check_small h).1
  exact w

theorem check_soundC {env : Env} {p : Program} {j : Job} {c : Contract} {fn : Fn} {F : Calls}
    (hl : Loaded env p) (h : check p j = some (c, fn)) (hu : ∀ u ∈ j.uses, u.Valid env p F) :
    ValidC env p c (fn.eval F) (fn.Pre F) := by
  have wf := check_wf h
  obtain ⟨hide, regs, m, S, outs, B, h0, ei, ⟨_, _, er⟩, eo, _, hp, hk, hc, hf⟩ := check_parts (check_small h).1
  have G : (j.cfg p).WF env F :=
    ⟨hl, rfl, fun i => Trie.get_ofList _ i, rfl, rfl, h0, fun i l e u h => hu u (usesTrie_get e u h), rfl⟩
  obtain ⟨l1, _, T, only, fol⟩ := runG_sound G er
  obtain ⟨l2, so⟩ := outAtoms_sound eo
  have base : B.base = j.nArg := l2.1.trans l1.1
  have nIn : fn.nIn = j.nArg := by rw [hf]
  have body : fn.body = B.body := by rw [hf]
  have sat : ∀ x, Sat F (fn.nodes F.fn x) j.nArg B.body := fun x => nIn ▸ body ▸ fn.nodes_sat F x wf
  have same : ∀ β x x', j.pub.map (x'.getD · 0) = j.pub.map (x.getD · 0) →
      T β (fn.nodes F.fn x') = T β (fn.nodes F.fn x) := by
    intro β x x' e
    refine only β _ _ fun a ha => pubNodes_sound (sat x') (sat x) (fun i hi hlt => ?_) (List.all_eq_true.1 hk a ha)
    rw [fn.nodes_in F x' i (nIn ▸ hlt), fn.nodes_in F x i (nIn ▸ hlt)]
    exact List.map_inj_left.1 e i hi
  classical
  refine ⟨fun β pv => if h : ∃ x : List W, j.pub.map (x.getD · 0) = pv then T β (fn.nodes F.fn h.choose) else [],
    fun β x s u K L P hP => ?_⟩
  have hpub : c.pub = j.pub := by rw [hc]
  have ex : ∃ x' : List W, j.pub.map (x'.getD · 0) = j.pub.map (x.getD · 0) := ⟨x, rfl⟩
  simp only [hpub, dite_eq_left ex, same β x _ ex.choose_spec]
  let cx : Ctx := ⟨env, β, fn.nodes F.fn x, fun i => x.getD i 0⟩
  have I : cx.Inputs j.nArg x := ⟨fun i hi => fn.nodes_in F x i (nIn ▸ hi), fun _ => rfl⟩
  have H : B.Holds F cx.σ := B.holds_of_sat (base ▸ sat x) (body ▸ hP)
  have ev : fn.eval F x = outs.map (·.eval cx.σ) := by
    show fn.outs.map _ = _
    rw [show fn.outs = outs by rw [hf]]
  subst hc
  have L' : Layout env p j.skeleton β := ⟨L.data, L.nowrap, L.align, L.sep⟩
  obtain ⟨R0, M0⟩ := initPre_sound (cx := cx) (rs := j.skeleton.all p) (s := s) I ei P.places
    ⟨fun l v e => by simp at e, fun _ _ => rfl⟩ (SMem.init_sound h0 P.data)
  obtain ⟨n, s', hr, R, safe⟩ := fol cx s s u rfl L' P.data (l2.2 _ _ H) ⟨P.rip, R0, M0, K⟩
  refine ⟨n, s', hr, ⟨toVal_sound I R.rip, fun e he => ?_, fun l hn => ?_, ?_⟩, safe⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨k, v, h1, h2, h3⟩ := so F cx 0 H e he
      refine place_is (cx := cx) R h2 fun w hw => ?_
      rw [h1, Nat.zero_add, ev]
      exact h3 w hw
    · obtain ⟨v, h1, h2⟩ := restPost_spec he
      refine place_is (cx := cx) R h1 fun w hw => ?_
      rw [h2]
      split
      · trivial
      · exact toVal_sound I hw
  · cases e : S.regs.get l with
    | none => exact R.regs.none l e
    | some v =>
      obtain ⟨val, hv⟩ := post_covers (k := j.nArg) (hide := hide) (outs := j.outs) (pl := .reg l) e
        (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_range.2 (R.regs.some l v e).2, rfl⟩))
      exact absurd hv (hn val)
  · refine SMem.Rel.post_mem (cx := cx) R.mem fun y hy => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (R.mem.present y.1 y.2 hy)
    exact post_covers (pl := .cell y.1 y.2) hv (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))

/-- If the symbolic executor accepts a job and the contracts that it applies are valid, then, for inputs that meet the
conditions it records, the code meets the returned contract: it terminates without fault, computes the returned word function,
touches only the named memory, and its trace depends on addresses and public inputs only. -/
theorem check_sound {env : Env} {p : Program} {j : Job} {c : Contract} {fn : Fn} {F : Calls}
    (hl : Loaded env p) (h : check p j = some (c, fn)) (hu : ∀ u ∈ j.uses, u.Valid env p F) :
    Valid env p c (fn.eval F) (fn.Pre F) :=
  (check_soundC hl h hu).valid (check_small h).2

theorem nodes_take (F : Calls) (fn : Fn) (x : List W) : fn.nodes F.fn (x.take fn.nIn) = fn.nodes F.fn x := by
  have : (List.range fn.nIn).map ((x.take fn.nIn).getD · 0) = (List.range fn.nIn).map (x.getD · 0) := by
    refine List.map_inj_left.2 fun i hi => ?_
    simp [List.getD_eq_getElem?_getD, List.mem_range.1 hi]
  simp only [Fn.nodes, this]

/-- The form in which an accepted job is used by its callers. -/
theorem check_use {env : Env} {p : Program} {j : Job} {c : Contract} {fn : Fn} {F : Calls} {f k : Nat}
    (hl : Loaded env p) (h : check p j = some (c, fn)) (hu : ∀ u ∈ j.uses, u.Valid env p F)
    (hf : ∀ x, F.fn f x = fn.eval F x) (hp : ∀ x, F.pre f x → fn.Pre F x) :
    Use.Valid env p F ⟨f, c, fn.nIn, k⟩ := by
  obtain ⟨T, hT⟩ := check_sound hl h hu
  refine ⟨T, fun β x s u L P hP => ?_⟩
  have h1 : fn.Pre F x := by
    have := hp _ hP
    simpa only [Fn.Pre, nodes_take] using this
  have h2 : F.fn f (x.take fn.nIn) = fn.eval F x := by
    rw [hf]; simp only [Fn.eval, nodes_take]
  simp only [h2]
  exact hT β x s u L P h1

end Isa.Sym
