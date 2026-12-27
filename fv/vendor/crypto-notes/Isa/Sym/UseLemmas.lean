import Isa.Sym.EvalSound
import Isa.Sym.AppSound
/-! # Soundness of the parts of applying a contract -/
namespace Isa.Sym
open Core X86
set_option linter.deprecated false

/-- The collected inputs describe `ξ`. -/
def InsIs (cx : Ctx) (a : Trie SV) (ξ : Nat → W) : Prop := ∀ i v, a.get i = some v → v.Is cx (ξ i)

theorem mapPtr_sound {cx : Ctx} {n μ b off v} (h : mapPtr n μ b off = some v) :
    v.Is cx (BaseMap.β n μ cx.β b + off) := by
  unfold mapPtr at h
  split at h
  · rename_i b' d hg
    cases h
    simp only [SV.Is, BaseMap.β_eq hg, BitVec.add_assoc]
  · cases h

theorem fetch_le {g c μ regs m B pl v B'} (e : fetch g c μ regs m B pl = some (v, B')) : B.le B' := by
  cases pl with
  | reg l => cases e; exact Bld.le_refl _
  | cell b k => exact fetchCell_le e

/-- The place holds the word `w`. -/
def PlaceHas (β : Nat → W) (rs : List Region) (s : State) : Place → W → Prop
  | .reg l, w => w = s.reg l
  | .cell b k, w => CellIs β rs s.mem b k w

theorem PlaceHas.is {env β rs s pl w x y v} (h : PlaceHas β rs s pl w) (hv : Val.Is env β x y v w) :
    Place.Is env β rs x y s (pl, v) := by
  cases pl with
  | reg l => cases h; exact hv
  | cell b k => exact ⟨w, hv, h⟩

theorem fetch_sound {F} {g : Cfg} {c μ regs sm B pl v B'} {cx : Ctx} {r0 m0} {s : State}
    (h : layoutOk g.p g.c c μ = true) (Rr : RegRel cx r0 regs s.reg) (Rm : SMem.Rel cx (g.c.all g.p) m0 sm s.mem)
    (e : fetch g c μ regs sm B pl = some (v, B')) (H : B'.Holds F cx.σ) :
    ∃ w, v.Is cx w ∧ PlaceHas (μ.β g.p.data.length cx.β) (c.all g.p) s pl w := by
  cases pl with
  | reg l => cases e; exact ⟨_, Rr.get l, rfl⟩
  | cell b k => exact fetchCell_sound h Rm e H

theorem SV.Is.unique {cx : Ctx} {v : SV} {a b : W} (h : v ≠ .poison) (ha : v.Is cx a) (hb : v.Is cx b) : a = b := by
  cases v <;> first | exact ha.trans hb.symm | exact absurd rfl h

theorem matchPre_le {g c μ regs m} : ∀ {l a B a' B'}, matchPre g c μ regs m l a B = some (a', B') → B.le B' := by
  intro l
  induction l with
  | nil => intro a B a' B' e; cases e; exact Bld.le_refl _
  | cons x l ih =>
    intro a B a' B' e
    obtain ⟨pl, v⟩ := x
    simp only [matchPre] at e
    split at e
    · cases e
    · rename_i w B1 h1
      refine Bld.le_trans (fetch_le h1) ?_
      split at e
      · split at e
        · exact Bld.le_trans (force_le ..) (ih e)
        · split at e
          · exact Bld.le_trans (force_le ..) (ih e)
          · cases e
      all_goals first | exact ih e | cases e | (split at e; exact ih e; cases e)

theorem matchPre_sound {F} {g : Cfg} {c μ regs sm} {cx : Ctx} {r0 m0} {s : State}
    (K : CodeOk cx.env cx.β) (hn : g.nData = g.p.data.length)
    (h : layoutOk g.p g.c c μ = true) (Rr : RegRel cx r0 regs s.reg) (Rm : SMem.Rel cx (g.c.all g.p) m0 sm s.mem) :
    ∀ {l a B a' B' ξ0 N0}, matchPre g c μ regs sm l a B = some (a', B') → B'.Holds F cx.σ → InsIs cx a ξ0 →
      (∀ i, N0 ≤ i → a.get i = none) →
      ∃ ξ N, InsIs cx a' ξ ∧ (∀ i, N ≤ i → a'.get i = none) ∧
        (∀ i, a.get i ≠ none → a'.get i ≠ none ∧ ξ i = ξ0 i) ∧
        ∀ x : List W, (∀ i, a'.get i ≠ none → x.getD i 0 = ξ i) →
          ∀ e ∈ l, Place.Is cx.env (μ.β g.p.data.length cx.β) (c.all g.p) x [] s e := by
  intro l
  induction l with
  | nil =>
    intro a B a' B' ξ0 N0 e _ I hN
    cases e
    exact ⟨ξ0, N0, I, hN, fun i hi => ⟨hi, rfl⟩, fun _ _ _ h => by cases h⟩
  | cons y l ih =>
    intro a B a' B' ξ0 N0 e H I hN
    obtain ⟨pl, v⟩ := y
    simp only [matchPre] at e
    split at e
    · cases e
    · rename_i w B1 h1
      have rest : ∀ v, matchPre g c μ regs sm l a B1 = some (a', B') →
          (∀ u x, w.Is cx u → Val.Is cx.env (μ.β g.p.data.length cx.β) x [] v u) →
          ∃ ξ N, InsIs cx a' ξ ∧ (∀ i, N ≤ i → a'.get i = none) ∧
            (∀ i, a.get i ≠ none → a'.get i ≠ none ∧ ξ i = ξ0 i) ∧
            ∀ x : List W, (∀ i, a'.get i ≠ none → x.getD i 0 = ξ i) →
              ∀ e ∈ (pl, v) :: l, Place.Is cx.env (μ.β g.p.data.length cx.β) (c.all g.p) x [] s e := by
        intro v e hv
        obtain ⟨u, iu, pu⟩ := fetch_sound h Rr Rm h1 ((matchPre_le e).2 _ _ H)
        obtain ⟨ξ, N, a1, a2, a3, a4⟩ := ih e H I hN
        refine ⟨ξ, N, a1, a2, a3, fun x hx z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact pu.is (hv u x iu)
        · exact a4 x hx z hz
      split at e
      · rename_i i
        split at e
        · rename_i hi
          have H1 := (matchPre_le e).2 _ _ H
          obtain ⟨u, iu, pu⟩ := fetch_sound h Rr Rm h1 ((force_le ..).2 _ _ H1)
          have hi' : a.get i = none := by simpa using hi
          obtain ⟨ξ, N, a1, a2, a3, a4⟩ := ih (ξ0 := fun j => if j = i then u else ξ0 j) (N0 := max N0 (i + 1)) e H
            (fun j z hz => by
              rw [Trie.get_set] at hz
              by_cases c : j = i
              · simp only [c, if_true] at hz ⊢; cases hz; exact force_sound H1 iu
              · simp only [c, if_false] at hz ⊢; exact I j z hz)
            (fun j hj => by rw [Trie.get_set, if_neg (by omega)]; exact hN j (by omega))
          refine ⟨ξ, N, a1, a2, fun j hj => ?_, fun x hx z hz => ?_⟩
          · have c : j ≠ i := fun c => hj (c ▸ hi')
            have := a3 j (by rw [Trie.get_set, if_neg c]; exact hj)
            simpa only [c, if_false] using this
          · rcases List.mem_cons.1 hz with rfl | hz
            · have := a3 i (by rw [Trie.get_set, if_pos rfl]; simp)
              refine pu.is ?_
              show u = x.getD i 0
              rw [hx i this.1, this.2, if_pos rfl]
            · exact a4 x hx z hz
        · split at e
          · rename_i hw
            have H1 := (matchPre_le e).2 _ _ H
            obtain ⟨u, iu, pu⟩ := fetch_sound h Rr Rm h1 ((force_le ..).2 _ _ H1)
            obtain ⟨ξ, N, a1, a2, a3, a4⟩ := ih e H I hN
            refine ⟨ξ, N, a1, a2, a3, fun x hx z hz => ?_⟩
            rcases List.mem_cons.1 hz with rfl | hz
            · have := a3 i (by rw [hw.1]; simp)
              refine pu.is ?_
              show u = x.getD i 0
              rw [hx i this.1, this.2]
              exact SV.Is.unique hw.2 (force_sound H1 iu) (I i _ hw.1)
            · exact a4 x hx z hz
          · cases e
      · split at e
        · rename_i hw; exact rest _ e fun u x iu => by rw [hw] at iu; exact iu
        · cases e
      · split at e
        · rename_i hw; exact rest _ e fun u x iu => by rw [hw] at iu; exact iu
        · cases e
      · split at e
        · rename_i b off hw
          refine rest _ e fun u x iu => ?_
          have := mapPtr_sound (cx := cx) hw
          have iu' := asPtr_sound K iu
          unfold mapPtr at hw
          split at hw
          · rw [← Option.some.inj hw] at iu' this; rw [← hn]; exact iu'.trans this.symm
          · cases hw
        · cases e
      · exact rest _ e fun _ _ _ => trivial
      · cases e
      · cases e

/-- The inputs of the callee as a list. -/
theorem matchPre_list {F} {g : Cfg} {c μ regs sm} {cx : Ctx} {r0 m0} {s : State} {l B a B'}
    (K : CodeOk cx.env cx.β) (hn : g.nData = g.p.data.length)
    (h : layoutOk g.p g.c c μ = true) (Rr : RegRel cx r0 regs s.reg) (Rm : SMem.Rel cx (g.c.all g.p) m0 sm s.mem)
    (e : matchPre g c μ regs sm l Trie.empty B = some (a, B')) (H : B'.Holds F cx.σ) :
    ∃ x : List W, (∀ i v, a.get i = some v → i < x.length ∧ v.Is cx (x.getD i 0)) ∧
      ∀ e ∈ l, Place.Is cx.env (μ.β g.p.data.length cx.β) (c.all g.p) x [] s e := by
  obtain ⟨ξ, N, a1, a2, _, a4⟩ := matchPre_sound (ξ0 := fun _ => 0) (N0 := 0) K hn h Rr Rm e H
    (fun i v hv => by simp [Trie.empty] at hv) (fun i _ => by simp [Trie.empty])
  have lt : ∀ i, a.get i ≠ none → i < N := fun i hi => Nat.lt_of_not_le fun c => hi (a2 i c)
  have key : ∀ i, a.get i ≠ none → ((List.range N).map ξ).getD i 0 = ξ i := fun i hi => by
    simp [List.getD, lt i hi]
  refine ⟨(List.range N).map ξ, fun i v hv => ?_, a4 _ key⟩
  have : a.get i ≠ none := by simp [hv]
  exact ⟨by simpa using lt i this, by rw [key i this]; exact a1 i v hv⟩

theorem argAtoms_sound {a : Trie SV} : ∀ {n i B l B'}, argAtoms a n i B = some (l, B') → B.le B' ∧
    ∀ F (cx : Ctx) (x : List W), B'.Holds F cx.σ → (∀ i v, a.get i = some v → i < x.length ∧ v.Is cx (x.getD i 0)) →
      l.map (·.eval cx.σ) = (x.drop i).take n := by
  intro n
  induction n with
  | zero => intro i B l B' e; cases e; exact ⟨Bld.le_refl _, fun _ _ _ _ _ => by simp⟩
  | succ n ih =>
    intro i B l B' e
    simp only [argAtoms] at e
    split at e
    · cases e
    · rename_i v hv
      split at e
      · cases e
      · rename_i y B1 h1
        split at e
        · cases e
        · rename_i ys B2 h2
          cases e
          obtain ⟨l1, s1⟩ := toAtom_sound h1
          obtain ⟨l2, s2⟩ := ih h2
          refine ⟨Bld.le_trans l1 l2, fun F cx x H hx => ?_⟩
          obtain ⟨lt, iv⟩ := hx i v hv
          rw [List.map_cons, s1 F cx _ (l2.2 _ _ H) iv, s2 F cx x H hx, List.drop_eq_getElem_cons lt, List.take_succ_cons]
          simp [List.getD, lt]

theorem postVal_sound {cx : Ctx} {n μ a base nOut} {x y : List W} {v : Val} {w : W}
    (K : CodeOk cx.env cx.β) (hx : ∀ i v, a.get i = some v → i < x.length ∧ v.Is cx (x.getD i 0))
    (hy : ∀ j, j < nOut → cx.σ (base + j) = y.getD j 0)
    (h : Val.Is cx.env (BaseMap.β n μ cx.β) x y v w) : (postVal n μ a base nOut v).Is cx w := by
  cases v with
  | c v => exact h
  | code j => exact h
  | any => trivial
  | low _ _ => trivial
  | ptr b off =>
    simp only [postVal]
    refine unPtr_sound K ?_
    cases e : mapPtr n μ b off with
    | none => trivial
    | some v => rw [show w = _ from h]; exact mapPtr_sound e
  | inp i =>
    simp only [postVal]
    cases e : a.get i with
    | none => trivial
    | some v => rw [show w = _ from h]; exact (hx i v e).2
  | out j =>
    simp only [postVal]
    split
    · rename_i c; exact (show w = _ from h).trans (hy j c).symm
    · trivial

theorem postRegs_sound {cx : Ctx} {r0 r' : Loc → W} {f : Val → SV} : ∀ {l : List (Place × Val)} {regs regs'} {r : Loc → W},
    postRegs f l regs = some regs' → RegRel cx r0 regs r →
    (∀ k v, (Place.reg k, v) ∈ l → (f v).Is cx (r' k)) → (∀ k, (∀ v, (Place.reg k, v) ∉ l) → r' k = r k) →
    RegRel cx r0 regs' r' := by
  intro l
  induction l with
  | nil =>
    intro regs regs' r e R _ h
    cases e
    rw [show r' = r from funext fun k => h k fun _ c => by cases c]; exact R
  | cons y l ih =>
    intro regs regs' r e R h1 h2
    obtain ⟨pl, v⟩ := y
    cases pl with
    | reg k =>
      simp only [postRegs] at e
      split at e
      · rename_i hk
        refine ih e (R.set hk (h1 k v (List.mem_cons_self ..))) (fun j u hu => h1 j u (List.mem_cons_of_mem _ hu))
          fun j hj => ?_
        by_cases c : j = k
        · simp [c]
        · simp only [c, if_false]
          refine h2 j fun u hu => ?_
          rcases List.mem_cons.1 hu with eq | hu
          · cases eq; exact c rfl
          · exact hj u hu
      · cases e
    | cell b k =>
      simp only [postRegs] at e
      refine ih e R (fun j u hu => h1 j u (List.mem_cons_of_mem _ hu)) fun j hj => h2 j fun u hu => ?_
      rcases List.mem_cons.1 hu with eq | hu
      · cases eq
      · exact hj u hu

theorem mem_postCells {f : Val → SV} {b k : Nat} {w : SV} : ∀ {l : List (Place × Val)},
    (b, k, w) ∈ postCells f l ↔ ∃ v, (Place.cell b k, v) ∈ l ∧ w = f v := by
  intro l
  induction l with
  | nil => simp [postCells]
  | cons y l ih =>
    obtain ⟨pl, v⟩ := y
    cases pl with
    | reg j => simp [postCells, ih]
    | cell b' k' =>
      simp only [postCells, List.mem_cons, ih, Prod.mk.injEq, Place.cell.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨u, h1, h2⟩)
        · exact ⟨v, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        · exact ⟨u, Or.inr h1, h2⟩
      · rintro ⟨u, ⟨⟨rfl, rfl⟩, rfl⟩ | h1, h2⟩
        · exact Or.inl ⟨rfl, rfl, h2⟩
        · exact Or.inr ⟨u, h1, h2⟩

end Isa.Sym
