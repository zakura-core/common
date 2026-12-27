import Isa.Sym.App
import Isa.Sym.MemSound
/-! # Soundness of the memory side of applying a contract -/
namespace Isa.Sym
open Core X86
set_option linter.deprecated false

theorem BaseMap.addr_β {n : Nat} {μ : BaseMap} {β : Nat → W} {b b' d : Nat} (h : μ.get n b = some (b', d)) (o : Nat) :
    addr (μ.β n β) b o = addr β b' (d + o) := by
  rw [← addr_add]; simp only [addr, BaseMap.β, h]

theorem BaseMap.β_eq {n : Nat} {μ : BaseMap} {β : Nat → W} {b b' d : Nat} (h : μ.get n b = some (b', d)) :
    μ.β n β b = β b' + BitVec.ofNat 64 d := by
  simp only [addr, BaseMap.β, h]

theorem BaseMap.get_data {n : Nat} (μ : BaseMap) {j : Nat} (h : j < n) : μ.get n j = some (j, 0) := by
  have : Nat.blt j n = true := by simpa using h
  simp [BaseMap.get, this]

theorem BaseMap.β_data {n : Nat} (μ : BaseMap) (β : Nat → W) {j : Nat} (h : j < n) : μ.β n β j = β j := by
  rw [BaseMap.β_eq (μ.get_data h)]; simp

theorem BaseMap.dataIn {p : Program} (μ : BaseMap) {β : Nat → W} {m : Mem} (h : DataIn p β m) :
    DataIn p (μ.β p.data.length β) m := by
  intro j d hj o ho
  rw [BaseMap.addr_β (μ.get_data (List.getElem?_eq_some_iff.1 hj).1), Nat.zero_add]
  exact h j d hj o ho

theorem pairsAll_spec {α : Type} {f : α → α → Bool} : ∀ {l : List α}, pairsAll f l = true →
    ∀ a ∈ l, ∀ b ∈ l, a = b ∨ f a b = true ∨ f b a = true := by
  intro l
  induction l with
  | nil => intro _ a h; cases h
  | cons x l ih =>
    intro h a ha b hb
    simp only [pairsAll, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact Or.inl (ea.trans eb.symm)
    · exact Or.inr (Or.inl (ea ▸ h.1 _ hb'))
    · exact Or.inr (Or.inr (eb ▸ h.1 _ ha'))
    · exact ih h.2 a ha' b hb'

theorem dataAligns_mem {l : List Data} : ∀ {j : Nat} {a : Nat × Nat × Nat}, a ∈ dataAligns j l →
    ∃ i d, l[i]? = some d ∧ a = (j + i, d.align, 0) := by
  induction l with
  | nil => intro j r h; cases h
  | cons d l ih =>
    intro j r h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, d, rfl, rfl⟩
    · obtain ⟨i, d', h1, rfl⟩ := ih h
      exact ⟨i + 1, d', by simpa using h1, by simp; omega⟩

/-- The alignments of a contract together with those of the data blocks hold. -/
theorem _root_.Isa.Layout.alignsOk {env p c β} (L : Layout env p c β) :
    Aligns.Ok (c.aligns ++ dataAligns 0 p.data) β := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact L.align a h
  · obtain ⟨i, d, h1, rfl⟩ := dataAligns_mem h
    simpa using (L.data i d h1).2

section
variable {p : Program} {c c' : Contract} {μ : BaseMap}

theorem layoutOk_regionsOk (h : layoutOk p c c' μ = true) : regionsOk p c' = true := by
  simp only [layoutOk, Bool.and_eq_true, List.all_eq_true] at h
  simp only [regionsOk, List.all_eq_true]
  intro r hr
  have := h.1.1 r hr
  unfold regionIn at this
  split at this
  · simp only [Bool.and_eq_true] at this; exact this.1.1.2
  · cases this

/-- Every region of the callee lies in one of the caller. -/
theorem layoutOk_image (h : layoutOk p c c' μ = true) {r : Region} (hr : r ∈ c'.all p) :
    ∃ b' d, μ.get p.data.length r.base = some (b', d) ∧ (d = 0 ∨ r.lo < r.hi) ∧ r.lo ≤ r.hi ∧
      (r.w = true → p.data.length ≤ b') ∧ (r ∉ c'.regions → b' < p.data.length) ∧
      ∃ x ∈ c.all p, x.base = b' ∧ x.lo ≤ d + r.lo ∧ d + r.hi ≤ x.hi ∧ (r.w = true → x.w = true) := by
  by_cases hc : r ∈ c'.regions
  · simp only [layoutOk, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1 r hc
    unfold regionIn BaseMap.region at this
    cases hg : μ.get p.data.length r.base with
    | none => simp [hg] at this
    | some e =>
      obtain ⟨b', d⟩ := e
      simp only [hg, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true'] at this
      obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := this
      obtain ⟨x, hx, a1, a2, a3, a4⟩ := accOk_iff.1 h4
      exact ⟨b', d, rfl, Or.inr h1, by omega, fun hw => by simpa [hw] using h3, fun hn => absurd hc hn,
        x, hx, a1, a2, by omega, a4⟩
  · rcases List.mem_append.1 hr with h1 | h1
    · obtain ⟨i, d, h2, e⟩ := dataRegions_mem h1
      have hlt : i < p.data.length := (List.getElem?_eq_some_iff.1 h2).1
      have hb : r.base = i := by rw [e]; simp
      refine ⟨i, 0, by rw [hb]; exact μ.get_data hlt, Or.inl rfl, by rw [e]; simp, fun hw => ?_, fun _ => hlt,
        r, List.mem_append_left _ h1, hb, by omega, by omega, id⟩
      rw [e] at hw; cases hw
    · exact absurd h1 hc

theorem alignIn_sound {n : Nat} {al : Aligns} {β : Nat → W} (hal : al.Ok β) {a : Nat × Nat × Nat}
    (h : alignIn n μ al a = true) : (μ.β n β a.1).toNat % a.2.1 = a.2.2 := by
  unfold alignIn at h
  split at h
  · rename_i b' d hg
    simp only [Bool.and_eq_true, Nat.beq_eq, List.any_eq_true] at h
    obtain ⟨h1, x, hx, ⟨h2, h3⟩, h4⟩ := h
    have h5 := hal x hx
    rw [BaseMap.β_eq hg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h1), BitVec.toNat_ofNat,
      Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h1), ← h2,
      ← Nat.mod_mod_of_dvd (β x.1).toNat (Nat.dvd_of_mod_eq_zero h3), h5, ← Nat.add_mod, h4]
  · cases h

theorem layoutOk_sound {env β} (h : layoutOk p c c' μ = true) (L : Layout env p c β) :
    Layout env p c' (μ.β p.data.length β) := by
  have val : ∀ {r : Region} {b' d : Nat} {x : Region}, μ.get p.data.length r.base = some (b', d) →
      (d = 0 ∨ r.lo < r.hi) → x ∈ c.all p → x.base = b' → d + r.hi ≤ x.hi →
      (μ.β p.data.length β r.base).toNat = (β b').toNat + d := by
    intro r b' d x hg h0 hx hb hh
    have := L.nowrap x hx
    rw [hb] at this
    have hlt := (β b').isLt
    rw [BaseMap.β_eq hg]
    exact addr_val (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j d hj
    rw [μ.β_data β (List.getElem?_eq_some_iff.1 hj).1]
    exact L.data j d hj
  · intro r hr
    obtain ⟨b', d, hg, h0, _, _, _, x, hx, hb, _, hh, _⟩ := layoutOk_image h hr
    have := L.nowrap x hx
    rw [val hg h0 hx hb hh, ← hb]; omega
  · intro a ha
    simp only [layoutOk, Bool.and_eq_true, List.all_eq_true] at h
    exact alignIn_sound L.alignsOk (h.2 a ha)
  · intro r hr r' hr' hw hne
    obtain ⟨b1, d1, g1, z1, _, w1, _, x, hx, xb, xl, xh, xw⟩ := layoutOk_image h hr
    obtain ⟨b2, d2, g2, z2, _, _, n2, y, hy, yb, yl, yh, _⟩ := layoutOk_image h hr'
    rw [val g1 z1 hx xb xh, val g2 z2 hy yb yh]
    by_cases hb : b1 = b2
    · have hc : r' ∈ c'.regions := Classical.byContradiction fun hn => by
        have := n2 hn; have := w1 hw; omega
      simp only [layoutOk, Bool.and_eq_true] at h
      subst hb
      have hne' : Nat.beq r.base r'.base = false := by
        cases hq : Nat.beq r.base r'.base
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hne
      have hne'' : Nat.beq r'.base r.base = false := by
        cases hq : Nat.beq r'.base r.base
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq).symm hne
      rcases pairsAll_spec h.1.2 r (writable_mem hr hw) r' hc with e | e | e
      · exact absurd (congrArg Region.base e) hne
      · simp [regionsApart, BaseMap.region, g1, g2, hw, hne', Region.apart] at e; omega
      · simp [regionsApart, BaseMap.region, g1, g2, hw, hne'', Region.apart] at e; omega
    · have := L.sep x hx y hy (xw hw) (by rw [xb, yb]; exact hb)
      rw [xb, yb] at this; omega

theorem layoutOk_safe {β e} (h : layoutOk p c c' μ = true)
    (s : Event.Safe (μ.β p.data.length β) (c'.all p) e) : Event.Safe β (c.all p) e := by
  rcases s with s | ⟨r, hr, o, h1, h2, h3, h4⟩
  · exact Or.inl s
  · obtain ⟨b', d, hg, _, _, _, _, x, hx, hb, hl, hh, hw⟩ := layoutOk_image h hr
    exact Or.inr ⟨x, hx, d + o, by omega, by omega, by rw [h3, BaseMap.addr_β hg, hb], fun hs => hw (h4 hs)⟩

theorem cellLen_spec {rs : List Region} {b k n : Nat} (h : cellLen rs b k = some n) :
    n ≤ 8 ∧ accOk rs b (8 * k) n false = true ∧ ∀ r ∈ rs, ∀ j, j < 8 → r.Has b (8 * k + j) → j < n := by
  unfold cellLen at h
  cases h8 : accOk rs b (8 * k) 8 false <;> simp only [h8, cond_true, cond_false] at h
  · have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    simp only [Bool.and_eq_true] at h2
    refine ⟨by simp at h1; omega, h2.1, fun r hr j hj hh => ?_⟩
    have := restOut_spec h2.2 hj hr hh; omega
  · cases h; exact ⟨Nat.le_refl _, h8, fun _ _ _ hj _ => hj⟩

theorem cell_cases {b k : Nat} {n : Nat}
    (h : (bif Nat.blt b p.data.length then none else cellLen c'.regions b k) = some n) :
    n ≤ 8 ∧ (∃ r ∈ c'.all p, r.base = b ∧ r.lo ≤ 8 * k ∧ 8 * k + n ≤ r.hi) ∧
      ∀ r ∈ c'.all p, ∀ j, j < 8 → r.Has b (8 * k + j) → j < n := by
  cases hb : Nat.blt b p.data.length <;> simp only [hb, cond_true, cond_false] at h
  · obtain ⟨h1, h2, h3⟩ := cellLen_spec h
    obtain ⟨r, hr, a1, a2, a3, _⟩ := accOk_iff.1 h2
    refine ⟨h1, ⟨r, List.mem_append_right _ hr, a1, a2, a3⟩, fun r hr j hj hh => ?_⟩
    rcases List.mem_append.1 hr with h4 | h4
    · obtain ⟨i, d, h5, rfl⟩ := dataRegions_mem h4
      have hlt : i < p.data.length := (List.getElem?_eq_some_iff.1 h5).1
      have hb' : ¬ b < p.data.length := by rw [← Nat.blt_eq, hb]; simp
      have := hh.1
      simp at this; omega
    · exact h3 r h4 j hj hh
  · cases h

theorem fetchCell_le {sm b k B v B'} (e : fetchCell p c' μ sm b k B = some (v, B')) : Bld.le B B' := by
  unfold fetchCell at e
  split at e
  · exact SMem.loadWord_le e
  · cases e

theorem fetchCell_sound {F} {cx : Ctx} {m0 m sm b k B v B'} (h : layoutOk p c c' μ = true)
    (R : SMem.Rel cx (c.all p) m0 sm m) (e : fetchCell p c' μ sm b k B = some (v, B')) (H : B'.Holds F cx.σ) :
    ∃ w, v.Is cx w ∧ CellIs (μ.β p.data.length cx.β) (c'.all p) m b k w := by
  unfold fetchCell at e
  split at e
  · rename_i b' d n hg hn
    obtain ⟨h1, ⟨r, hr, rfl, a2, a3⟩, h3⟩ := cell_cases hn
    obtain ⟨b2, d2, hg2, _, _, _, _, x, hx, hb, hl, hh, _⟩ := layoutOk_image h hr
    rw [hg] at hg2; cases hg2
    refine ⟨_, SMem.loadWord_sound R h1 (accOk_iff.2 ⟨x, hx, hb, by omega, by omega, by simp⟩) e H, ?_⟩
    intro y hy j hj hh
    rw [byteOf_rd _ _ _ _ _ _ (h3 y hy j hj hh) h1, BaseMap.addr_β hg, Nat.add_assoc]
  · cases e

theorem putCells_le {rs} : ∀ {l sm sm' B B'}, putCells p rs c' μ sm l B = some (sm', B') → Bld.le B B' := by
  intro l
  induction l with
  | nil => intro sm sm' B B' e; cases e; exact Bld.le_refl _
  | cons x l ih =>
    intro sm sm' B B' e
    obtain ⟨b, k, v⟩ := x
    simp only [putCells] at e
    split at e
    · rename_i b' d n _ _
      cases ha : accOk rs b' (d + 8 * k) n true <;> simp only [ha, cond_true, cond_false] at e
      · cases e
      · split at e
        · cases e
        · rename_i h1; exact Bld.le_trans (SMem.storeWord_le h1) (ih e)
    · cases e

theorem putCells_sound {F} {cx : Ctx} {rs m0 m'} (L : Lay cx.β rs) : ∀ {l sm sm' m B B'},
    SMem.Rel cx rs m0 sm m →
    (∀ x ∈ l, ∃ w, x.2.2.Is cx w ∧ CellIs (μ.β p.data.length cx.β) (c'.all p) m' x.1 x.2.1 w) →
    (∀ a, m' a = m a ∨ ∃ r ∈ c'.regions, ∃ o, r.Has r.base o ∧ a = addr (μ.β p.data.length cx.β) r.base o ∧
      ∃ v, (r.base, o / 8, v) ∈ l) →
    putCells p rs c' μ sm l B = some (sm', B') → B'.Holds F cx.σ → SMem.Rel cx rs m0 sm' m' := by
  intro l
  induction l with
  | nil =>
    intro sm sm' m B B' R _ hf e _
    cases e
    have : m' = m := funext fun a => by
      rcases hf a with h | ⟨_, _, _, _, _, _, h⟩
      · exact h
      · cases h
    rw [this]; exact R
  | cons x l ih =>
    intro sm sm' m B B' R hc hf e H
    obtain ⟨b, k, v⟩ := x
    simp only [putCells] at e
    split at e
    · rename_i b' d n hg hn
      obtain ⟨h1, ⟨r, hr, rb, a2, a3⟩, h3⟩ := cell_cases hn
      cases ha : accOk rs b' (d + 8 * k) n true <;> simp only [ha, cond_true, cond_false] at e
      · cases e
      · split at e
        · cases e
        · rename_i sm1 B1 hs
          obtain ⟨w, iw, cw⟩ := hc _ (List.mem_cons_self ..)
          have U := @mix_upd cx.β m m' b' (d + 8 * k) n (fun j => byteOf [w] j) fun j hj => by
            rw [Nat.add_assoc, ← BaseMap.addr_β hg]
            exact cw r hr j (by omega) ⟨rb, by simp only; omega, by simp only; omega⟩
          have R1 := SMem.storeWord_sound L R h1 ha U iw hs ((putCells_le e).2 _ _ H)
          refine ih R1 (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (fun a => ?_) e H
          rw [mix]
          split
          · exact Or.inl rfl
          · rename_i hne
            rcases hf a with h | ⟨y, hy, o, hh, ea, u, hu⟩
            · exact Or.inl h
            · rcases List.mem_cons.1 hu with eq | hu
              · exfalso
                simp only [Prod.mk.injEq] at eq
                obtain ⟨e1, e2, _⟩ := eq
                have eo : o = 8 * k + o % 8 := by omega
                apply hne
                refine ⟨o % 8, h3 y (List.mem_append_right _ hy) _ (by omega) (by rw [← eo, ← e1]; exact hh), ?_⟩
                rw [ea, e1, BaseMap.addr_β hg, Nat.add_assoc, ← eo]
              · exact Or.inr ⟨y, hy, o, hh, ea, u, hu⟩
    · cases e

end
end Isa.Sym
