import Isa.Sym.Mem
import Isa.Sym.Bytes
import Isa.Sym.ValueSound
/-! # Soundness of the symbolic memory -/
namespace Isa.Sym
open Core X86
set_option linter.deprecated false

/-- The word `w` has the bytes of the cell, but for those in `unk`. -/
def PartIs (β : Nat → W) (rs : List Region) (m : Mem) (b k : Nat) (w : W) (unk : List Nat) : Prop :=
  ∀ r ∈ rs, ∀ j, j < 8 → r.Has b (8 * k + j) → j ∉ unk → m (addr β b (8 * k + j)) = byteOf [w] j

theorem _root_.Isa.CellIs.part {β rs m b k w} (h : CellIs β rs m b k w) (unk) : PartIs β rs m b k w unk :=
  fun r hr j hj hh _ => h r hr j hj hh

theorem within_iff {r n j : Nat} : within r n j = true ↔ r ≤ j ∧ j < r + n := by simp [within]

theorem mem_allBytes {j : Nat} (h : j < 8) : j ∈ allBytes := by simp [allBytes]; omega

/-- The symbolic memory `sm` describes `m`, which has come from `m0` by stores to the written cells. -/
structure SMem.Rel (cx : Ctx) (rs : List Region) (m0 : Mem) (sm : SMem) (m : Mem) : Prop where
  bytes : ∀ b k c f, sm.raw b k = some (c, f) → ∃ w, c.1.Is cx w ∧ PartIs cx.β rs m b k w c.2
  frame : ∀ a, m a = m0 a ∨
    ∃ r ∈ rs, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr cx.β r.base o ∧ (r.base, o / 8) ∈ sm.written
  flag : ∀ b k v, sm.raw b k = some (v, true) → (b, k) ∈ sm.written
  present : ∀ b k, (b, k) ∈ sm.written → (sm.getCell b k).isSome = true

theorem SMem.Rel.part {cx rs m0 sm m} (R : SMem.Rel cx rs m0 sm m) {b k r n v} (h : sm.getPart b k r n = some v) :
    ∃ w, v.Is cx w ∧ ∀ y ∈ rs, ∀ j, j < 8 → y.Has b (8 * k + j) → r ≤ j → j < r + n →
      m (addr cx.β b (8 * k + j)) = byteOf [w] j := by
  simp only [SMem.getPart, Option.map_eq_some_iff] at h
  obtain ⟨⟨c, f⟩, e, rfl⟩ := h
  obtain ⟨w, i, p⟩ := R.bytes _ _ _ _ e
  simp only [Cell.view]
  cases ha : c.2.any (within r n) <;> simp only [cond_true, cond_false]
  · refine ⟨w, i, fun y hy j hj hh h1 h2 => p y hy j hj hh fun hm => ?_⟩
    have : c.2.any (within r n) = true := List.any_eq_true.2 ⟨j, hm, within_iff.2 ⟨h1, h2⟩⟩
    rw [ha] at this; cases this
  · obtain ⟨u, hu⟩ := cellIs_exists cx.β rs m b k
    exact ⟨u, trivial, fun y hy j hj hh _ _ => hu y hy j hj hh⟩

theorem SMem.Rel.cells {cx rs m0 sm m} (R : SMem.Rel cx rs m0 sm m) (b k v) (h : sm.getCell b k = some v) :
    ∃ w, v.Is cx w ∧ CellIs cx.β rs m b k w := by
  obtain ⟨w, i, p⟩ := R.part h
  exact ⟨w, i, fun y hy j hj hh => p y hy j hj hh (by omega) (by omega)⟩

theorem accOk_iff {rs : List Region} {b o size : Nat} {st : Bool} :
    accOk rs b o size st = true ↔
      ∃ r ∈ rs, r.base = b ∧ r.lo ≤ o ∧ o + size ≤ r.hi ∧ (st = true → r.w = true) := by
  simp only [accOk, List.any_eq_true, Region.covers, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨r, hr, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨r, hr, h1, h2, h3, fun h => by simpa [h] using h4⟩
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    exact ⟨r, hr, ⟨⟨h1, h2⟩, h3⟩, by cases st <;> simp_all⟩

theorem accOk_safe {rs : List Region} {β : Nat → W} {b o : Nat} {e : Event}
    (h : accOk rs b o e.size e.isStore = true) (ha : e.addr = addr β b o) : Event.Safe β rs e := by
  obtain ⟨r, hr, rfl, h2, h3, h4⟩ := accOk_iff.1 h
  exact Or.inr ⟨r, hr, o, h2, h3, ha, h4⟩

theorem accOk_read {rs : List Region} {b o size : Nat} {st : Bool} (h : accOk rs b o size st = true) :
    accOk rs b o size false = true := by
  obtain ⟨r, hr, h1, h2, h3, _⟩ := accOk_iff.1 h
  exact accOk_iff.2 ⟨r, hr, h1, h2, h3, by simp⟩

theorem accOk_sub {rs : List Region} {b o size o' size' : Nat} {st : Bool} (h : accOk rs b o size st = true)
    (h1 : o ≤ o') (h2 : o' + size' ≤ o + size) : accOk rs b o' size' st = true := by
  obtain ⟨r, hr, a, a1, a2, a3⟩ := accOk_iff.1 h
  exact accOk_iff.2 ⟨r, hr, a, by omega, by omega, a3⟩

theorem restOut_spec {rs : List Region} {b k r n j : Nat} (h : restOut rs b k r n = true) (hj : j < 8)
    {x : Region} (hx : x ∈ rs) (hh : x.Has b (8 * k + j)) : r ≤ j ∧ j < r + n := by
  have hm : j ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by simp; omega
  have := List.all_eq_true.1 h j hm
  have ha : accOk rs b (8 * k + j) 1 false = true := accOk_iff.2 ⟨x, hx, hh.1, hh.2.1, hh.2.2, by simp⟩
  simpa [ha] using this

namespace SMem

theorem raw_put (m : SMem) (b k : Nat) (x : Cell × Bool) (l : List (Nat × Nat)) (b' k' : Nat) :
    (SMem.mk (m.put b k x) l).raw b' k' = if b' = b ∧ k' = k then some x else m.raw b' k' := by
  simp only [raw, put, Trie.get_set]
  by_cases hb : b' = b
  · subst hb
    simp only [if_true, true_and, Trie.get_set]
    cases m.cells.get b' <;> simp
  · simp [hb]

theorem getCell_put (m : SMem) (b k : Nat) (x : Cell × Bool) (l : List (Nat × Nat)) (b' k' : Nat) :
    (SMem.mk (m.put b k x) l).getCell b' k' = if b' = b ∧ k' = k then some (x.1.view 0 8) else m.getCell b' k' := by
  simp only [getCell, getPart, raw_put]; split <;> rfl

theorem getCell_setCell (m : SMem) (b k : Nat) (v : SV) (b' k' : Nat) :
    (m.setCell b k v).getCell b' k' = if b' = b ∧ k' = k then some v else m.getCell b' k' :=
  getCell_put ..

theorem setCell_written (m : SMem) (b k : Nat) (v : SV) : (m.setCell b k v).written = m.written := rfl

theorem setCell_sound {cx rs m0 sm m b k v w} (R : Rel cx rs m0 sm m) (hv : v.Is cx w)
    (hc : CellIs cx.β rs m b k w) : Rel cx rs m0 (sm.setCell b k v) m where
  bytes := by
    intro b' k' v' f h
    rw [setCell, raw_put] at h
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; exact ⟨w, hv, hc.part _⟩
    · exact R.bytes _ _ _ _ h
  frame := R.frame
  flag := by
    intro b' k' v' h
    rw [setCell, raw_put] at h
    split at h
    · cases h
    · exact R.flag _ _ _ h
  present := by
    intro b' k' h
    rw [getCell_setCell]; split
    · rfl
    · exact R.present _ _ h

theorem storeCell_cells (m : SMem) (b k : Nat) (v : Cell) : (m.storeCell b k v).cells = m.put b k (v, true) := by
  unfold storeCell; split <;> rfl

theorem raw_storeCell (m : SMem) (b k : Nat) (v : Cell) (b' k' : Nat) :
    (m.storeCell b k v).raw b' k' = if b' = b ∧ k' = k then some (v, true) else m.raw b' k' := by
  unfold storeCell; split <;> exact raw_put ..

theorem getCell_storeCell (m : SMem) (b k : Nat) (v : Cell) (b' k' : Nat) :
    (m.storeCell b k v).getCell b' k' = if b' = b ∧ k' = k then some (v.view 0 8) else m.getCell b' k' := by
  simp only [getCell, getPart, raw_storeCell]; split <;> rfl

theorem written_storeCell {m : SMem} (hf : ∀ b k v, m.raw b k = some (v, true) → (b, k) ∈ m.written)
    (b k : Nat) (v : Cell) (x : Nat × Nat) :
    x ∈ (m.storeCell b k v).written ↔ x = (b, k) ∨ x ∈ m.written := by
  unfold storeCell; split
  · rename_i h
    constructor
    · exact Or.inr
    · rintro (rfl | h')
      · exact hf _ _ _ h
      · exact h'
  · simp

end SMem

theorem dataRegions_mem {l : List Data} : ∀ {j : Nat} {r : Region}, r ∈ dataRegions j l →
    ∃ i d, l[i]? = some d ∧ r = ⟨j + i, 0, d.size, false⟩ := by
  induction l with
  | nil => intro j r h; cases h
  | cons d l ih =>
    intro j r h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, d, rfl, rfl⟩
    · obtain ⟨i, d', h1, rfl⟩ := ih h
      exact ⟨i + 1, d', by simpa using h1, by simp; omega⟩

theorem mem_dataRegions {l : List Data} : ∀ {j i : Nat} {d : Data}, l[i]? = some d →
    (⟨j + i, 0, d.size, false⟩ : Region) ∈ dataRegions j l := by
  induction l with
  | nil => intro j i d h; simp at h
  | cons d0 l ih =>
    intro j i d h
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self ..
    | succ i =>
      have := @ih (j + 1) i d (by simpa using h)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      exact List.mem_cons_of_mem _ this

/-- No region of the contract is placed in a data block. -/
def regionsOk (p : Program) (c : Contract) : Bool := c.regions.all fun r => Nat.ble p.data.length r.base

theorem regionsOk_spec {p : Program} {c : Contract} (h : regionsOk p c = true) {r : Region} (hr : r ∈ c.regions) :
    p.data.length ≤ r.base := by simpa using List.all_eq_true.1 h r hr

theorem writable_mem {p : Program} {c : Contract} {r : Region} (hr : r ∈ c.all p) (hw : r.w = true) :
    r ∈ c.regions := by
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨i, d, _, rfl⟩ := dataRegions_mem h; cases hw
  · exact h

namespace SMem

theorem init_sound {cx : Ctx} {p : Program} {c : Contract} {m : Mem} (hc : regionsOk p c = true)
    (hd : DataIn p cx.β m) : Rel cx (c.all p) m (init p.data) m where
  bytes := by
    intro b k v f h
    simp only [raw, init, Trie.get_ofList, List.getElem?_map] at h
    cases hb : p.data[b]? with
    | none => simp [hb] at h
    | some d =>
      simp only [hb, Option.map_some, Trie.get_ofList, List.getElem?_map] at h
      cases hk : d.words[k]? with
      | none => simp [hk] at h
      | some w =>
        simp only [hk, Option.map_some, Option.some.injEq] at h
        cases h
        refine ⟨w, rfl, ?_⟩
        intro r hr j hj hh _
        have hlt : b < p.data.length := (List.getElem?_eq_some_iff.1 hb).1
        rcases List.mem_append.1 hr with h | h
        · obtain ⟨i, d', h1, rfl⟩ := dataRegions_mem h
          obtain ⟨e, _, h3⟩ := hh
          simp only [Nat.zero_add] at e h3
          subst e
          rw [hb] at h1; cases h1
          rw [hd _ _ hb _ h3]
          have e1 : (8 * k + j) / 8 = k := by omega
          have e2 : (8 * k + j) % 8 = j % 8 := by omega
          have e3 : j / 8 = 0 := by omega
          simp [byteOf, e1, e2, e3, hk]
        · have := regionsOk_spec hc h
          have := hh.1
          omega
  frame := fun _ => Or.inl rfl
  flag := by
    intro b k v h
    simp only [raw, init, Trie.get_ofList, List.getElem?_map] at h
    cases hb : p.data[b]? with
    | none => simp [hb] at h
    | some d =>
      simp only [hb, Option.map_some, Trie.get_ofList, List.getElem?_map] at h
      cases hk : d.words[k]? <;> simp [hk] at h
  present := by intro b k h; cases h

/-- The data blocks stay as they are. -/
theorem Rel.data {cx : Ctx} {p : Program} {c : Contract} {m0 m : Mem} {sm : SMem} (hc : regionsOk p c = true)
    (L : Lay cx.β (c.all p)) (R : Rel cx (c.all p) m0 sm m) (hd : DataIn p cx.β m0) : DataIn p cx.β m := by
  intro j d hj o ho
  rcases R.frame (addr cx.β j o) with h | ⟨r, hr, hw, o', hh, e, _⟩
  · rw [h, hd j d hj o ho]
  · have hm := @mem_dataRegions p.data 0 j d hj
    have := (L.addr_inj hr (List.mem_append_left _ hm) hw hh (b' := j) (o' := o) ⟨by simp, by simp, ho⟩ e.symm).1
    have h1 := regionsOk_spec hc (writable_mem hr hw)
    have hlt : j < p.data.length := (List.getElem?_eq_some_iff.1 hj).1
    omega

/-- The frame condition in the form of `Contract.Post.mem`. -/
theorem Rel.post_mem {cx : Ctx} {p : Program} {c : Contract} {m0 m : Mem} {sm : SMem}
    (R : Rel cx (c.all p) m0 sm m) (h : ∀ x ∈ sm.written, ∃ v, (Place.cell x.1 x.2, v) ∈ c.post) (a : W) :
    m a = m0 a ∨ ∃ r ∈ c.regions, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr cx.β r.base o ∧
      ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post := by
  rcases R.frame a with h' | ⟨r, hr, hw, o, hh, e, hx⟩
  · exact Or.inl h'
  · exact Or.inr ⟨r, writable_mem hr hw, hw, o, hh, e, h _ hx⟩

theorem nilOk (β : Nat → W) : Aligns.Ok [] β := by intro a h; cases h

theorem vExt_le (v lo len B) : Bld.le B (vExt v lo len B).2 := mkOp_le ..
theorem vShl_le (v k B) : Bld.le B (vShl v k B).2 := mkOp_le ..
theorem vOr_le (v w B) : Bld.le B (vOr v w B).2 := mkOp_le ..

theorem vExt_sound {F} {cx : Ctx} {v lo len B u} (h : (vExt v lo len B).2.Holds F cx.σ) (hv : v.Is cx u) :
    (vExt v lo len B).1.Is cx (u.ext lo len) :=
  mkOp_sound (v := 0) (w := 0) (nilOk _) h hv rfl rfl

theorem vShl_sound {F} {cx : Ctx} {v k B u} (hk : k ≤ 64) (h : (vShl v k B).2.Holds F cx.σ) (hv : v.Is cx u) :
    (vShl v k B).1.Is cx (u <<< k) := by
  have := mkOp_sound (w := 0) (nilOk _) h hv rfl rfl
  have e : Op.eval .shl u (BitVec.ofNat 64 k) 0 = u <<< k := by
    have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    simp only [Op.eval, this]
    split
    · rfl
    · rw [BitVec.shiftLeft_eq_zero (by omega)]; rfl
  rwa [e] at this

theorem vOr_sound {F} {cx : Ctx} {v w B u u'} (h : (vOr v w B).2.Holds F cx.σ) (hv : v.Is cx u) (hw : w.Is cx u') :
    (vOr v w B).1.Is cx (u ||| u') :=
  mkOp_sound (w := 0) (nilOk _) h hv hw rfl

theorem some_pair {α β : Type} {x : α × β} {a b} (h : some x = some (a, b)) : a = x.1 ∧ b = x.2 := by
  cases h; exact ⟨rfl, rfl⟩

theorem loadWord_le {sm : SMem} {b o len B v B'} (e : sm.loadWord b o len B = some (v, B')) : Bld.le B B' := by
  simp only [loadWord] at e
  split at e
  · cases e
  · cases h1 : Nat.ble (o % 8 + len) 8 <;> simp only [h1, cond_true, cond_false] at e
    · split at e
      · cases e
      · obtain ⟨rfl, rfl⟩ := some_pair e
        exact Bld.le_trans (vExt_le ..) (Bld.le_trans (vExt_le ..) (Bld.le_trans (vShl_le ..) (vOr_le ..)))
    · cases h2 : Nat.beq len 8 <;> simp only [h2, cond_true, cond_false] at e
      · obtain ⟨rfl, rfl⟩ := some_pair e; exact vExt_le ..
      · cases e; exact Bld.le_refl _

theorem loadWord_sound {F} {cx : Ctx} {rs m0 m} {sm : SMem} {b o len B v B'} (R : Rel cx rs m0 sm m)
    (hl : len ≤ 8) (ha : accOk rs b o len false = true) (e : sm.loadWord b o len B = some (v, B'))
    (H : B'.Holds F cx.σ) : v.Is cx (rd m cx.β b o len) := by
  obtain ⟨x, hx, hb, h1, h2, -⟩ := accOk_iff.1 ha
  have eo : o = 8 * (o / 8) + o % 8 := by omega
  simp only [loadWord] at e
  split at e
  · cases e
  · rename_i v0 hv0
    obtain ⟨w0, i0, c0⟩ := R.part hv0
    cases h3 : Nat.ble (o % 8 + len) 8 <;> simp only [h3, cond_true, cond_false] at e
    · have h3' : 8 < o % 8 + len := by
        have : ¬ (o % 8 + len ≤ 8) := by rw [← Nat.ble_eq, h3]; simp
        omega
      split at e
      · cases e
      · rename_i v1 hv1
        obtain ⟨w1, i1, c1⟩ := R.part hv1
        obtain ⟨rfl, rfl⟩ := some_pair e
        rw [eo, rd_two m cx.β b (o / 8) (o % 8) len w0 w1 (by omega) h3' hl
          (fun j a1 a2 => c0 x hx j a2 ⟨hb, by omega, by omega⟩ a1 (by omega))
          (fun j a1 => c1 x hx j (by omega) ⟨hb, by omega, by omega⟩ (by omega) (by omega)), ← eo]
        have H3 := (vOr_le ..).2 _ _ H
        have H2 := (vShl_le ..).2 _ _ H3
        have H1 := (vExt_le ..).2 _ _ H2
        exact vOr_sound H (vExt_sound H1 i0) (vShl_sound (by omega) H3 (vExt_sound H2 i1))
    · have h3' : o % 8 + len ≤ 8 := by rw [← Nat.ble_eq]; exact h3
      have key := rd_one m cx.β b (o / 8) (o % 8) len w0 h3'
        (fun j a1 a2 => c0 x hx j (by omega) ⟨hb, by omega, by omega⟩ a1 a2)
      rw [← eo] at key
      cases h4 : Nat.beq len 8 <;> simp only [h4, cond_true, cond_false] at e
      · obtain ⟨rfl, rfl⟩ := some_pair e; rw [key]; exact vExt_sound H i0
      · cases e
        have : len = 8 := by simpa using h4
        subst this
        have : o % 8 = 0 := by omega
        rw [key, this, ext_full]; exact i0

theorem loadN_le {sm : SMem} {b} : ∀ {n o size B l B'}, sm.loadN b n o size B = some (l, B') → Bld.le B B' := by
  intro n
  induction n with
  | zero => intro o size B l B' e; cases e; exact Bld.le_refl _
  | succ n ih =>
    intro o size B l B' e
    simp only [loadN] at e
    split at e
    · cases e
    · rename_i h1
      split at e
      · cases e
      · rename_i h2
        cases e
        exact Bld.le_trans (loadWord_le h1) (ih h2)

theorem rd_zero (m : Mem) (β : Nat → W) (b o : Nat) : rd m β b o 0 = 0 := rfl

theorem loadN_sound {F} {cx : Ctx} {rs m0 m} {sm : SMem} {b} (R : Rel cx rs m0 sm m) :
    ∀ {n o size B l B'}, n = (size + 7) / 8 → accOk rs b o size false = true →
      sm.loadN b n o size B = some (l, B') → B'.Holds F cx.σ →
      ∀ i, (l.getD i (.c 0)).Is cx (rd m cx.β b (o + 8 * i) (min 8 (size - 8 * i))) := by
  intro n
  induction n with
  | zero =>
    intro o size B l B' hn _ e _ i
    cases e
    have : min 8 (size - 8 * i) = 0 := by omega
    rw [this, rd_zero]; rfl
  | succ n ih =>
    intro o size B l B' hn ha e H i
    simp only [loadN] at e
    split at e
    · cases e
    · rename_i h1
      split at e
      · cases e
      · rename_i h2
        cases e
        cases i with
        | zero =>
          exact loadWord_sound R (by omega) (accOk_sub ha (by omega) (by omega)) h1 ((loadN_le h2).2 _ _ H)
        | succ i =>
          by_cases hs : 8 ≤ size
          · have := ih (by omega) (accOk_sub ha (by omega) (by omega)) h2 H i
            rw [show o + 8 + 8 * i = o + 8 * (i + 1) by omega,
              show size - 8 - 8 * i = size - 8 * (i + 1) by omega] at this
            exact this
          · have : n = 0 := by omega
            subst this
            cases h2
            have : min 8 (size - 8 * (i + 1)) = 0 := by omega
            rw [this, rd_zero]; rfl

theorem load_le {sm : SMem} {b o size B l B'} (e : sm.load b o size B = some (l, B')) : Bld.le B B' := loadN_le e

theorem load_sound {F} {cx : Ctx} {rs m0 m} {sm : SMem} {b o size B l B'} (R : Rel cx rs m0 sm m)
    (ha : accOk rs b o size false = true) (e : sm.load b o size B = some (l, B')) (H : B'.Holds F cx.σ) (i : Nat) :
    (l.getD i (.c 0)).Is cx (m.word (addr cx.β b o) size i) := by
  rw [word_eq_rd]; exact loadN_sound R rfl ha e H i

end SMem

/-- `m'` is `m` with the `n` bytes from offset `o` on replaced by `g 0, g 1, ..`. -/
structure Upd (β : Nat → W) (m m' : Mem) (b o n : Nat) (g : Nat → Byte) : Prop where
  inn : ∀ j, j < n → m' (addr β b (o + j)) = g j
  out : ∀ a, (∀ j, j < n → a ≠ addr β b (o + j)) → m' a = m a

open Classical in
/-- The memory that has taken over from `m'` the `n` bytes from offset `o` on. -/
noncomputable def mix (β : Nat → W) (m m' : Mem) (b o n : Nat) : Mem :=
  fun a => if ∃ j, j < n ∧ a = addr β b (o + j) then m' a else m a

theorem mix_upd {β m m' b o n g} (h : ∀ j, j < n → m' (addr β b (o + j)) = g j) :
    Upd β m (mix β m m' b o n) b o n g where
  inn := fun j hj => by rw [mix, if_pos ⟨j, hj, rfl⟩, h j hj]
  out := fun a ha => by rw [mix, if_neg]; rintro ⟨j, hj, e⟩; exact ha j hj e

theorem Upd.split {β m m' b o n g} (U : Upd β m m' b o n g) (n1 : Nat) (h : n1 ≤ n) :
    Upd β m (mix β m m' b o n1) b o n1 g ∧
      Upd β (mix β m m' b o n1) m' b (o + n1) (n - n1) (fun j => g (n1 + j)) := by
  refine ⟨mix_upd fun j hj => U.inn j (by omega), fun j hj => ?_, fun a ha => ?_⟩
  · rw [Nat.add_assoc]; exact U.inn _ (by omega)
  · rw [mix]; split
    · rfl
    · rename_i hn
      apply U.out
      intro j hj e
      by_cases h1 : j < n1
      · exact hn ⟨j, h1, e⟩
      · exact ha (j - n1) (by omega) (by rw [e]; congr 1; omega)

theorem Upd.congr {β m m' b o n g g'} (U : Upd β m m' b o n g) (h : ∀ j, j < n → g j = g' j) :
    Upd β m m' b o n g' := ⟨fun j hj => (U.inn j hj).trans (h j hj), U.out⟩

namespace SMem

theorem storeCell_sound {cx : Ctx} {rs m0 m m'} {sm : SMem} {b k r n} {v : Cell} {w g} (L : Lay cx.β rs)
    (R : Rel cx rs m0 sm m) (hn : r + n ≤ 8) (ha : accOk rs b (8 * k + r) n true = true)
    (U : Upd cx.β m m' b (8 * k + r) n g) (hv : v.1.Is cx w) (hc : PartIs cx.β rs m' b k w v.2) :
    Rel cx rs m0 (sm.storeCell b k v) m' := by
  obtain ⟨x, hx, hb, h1, h2, h3⟩ := accOk_iff.1 ha
  have hw := h3 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b' k' v' f h
    rw [raw_storeCell] at h
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; exact ⟨w, hv, hc⟩
    · rename_i ne
      obtain ⟨w', i', c'⟩ := R.bytes _ _ _ _ h
      refine ⟨w', i', fun y hy j hj hh hu => ?_⟩
      rw [U.out _ fun i hi e => ?_, c' y hy j hj hh hu]
      have := L.addr_inj hx hy hw (b := b) (o := 8 * k + r + i) ⟨hb, by omega, by omega⟩ hh e.symm
      exact ne ⟨this.1.symm, by omega⟩
  · intro a
    by_cases h : ∀ j, j < n → a ≠ addr cx.β b (8 * k + r + j)
    · rw [U.out a h]
      rcases R.frame a with h' | ⟨y, hy, hw', o, hh, e, hm⟩
      · exact Or.inl h'
      · exact Or.inr ⟨y, hy, hw', o, hh, e, (written_storeCell R.flag ..).2 (Or.inr hm)⟩
    · have : ∃ j, j < n ∧ a = addr cx.β b (8 * k + r + j) := by
        apply Classical.byContradiction
        intro hne
        exact h fun j hj e => hne ⟨j, hj, e⟩
      obtain ⟨j, hj, e⟩ := this
      refine Or.inr ⟨x, hx, hw, 8 * k + r + j, ⟨rfl, by omega, by omega⟩, by rw [hb]; exact e,
        (written_storeCell R.flag ..).2 (Or.inl ?_)⟩
      rw [hb, show (8 * k + r + j) / 8 = k by omega]
  · intro b' k' v' h
    rw [raw_storeCell] at h
    rw [written_storeCell R.flag]
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact Or.inl rfl
    · exact Or.inr (R.flag _ _ _ h)
  · intro b' k' h
    rw [getCell_storeCell]
    split
    · rfl
    · rename_i ne
      rcases (written_storeCell R.flag ..).1 h with e | h
      · cases e; exact absurd ⟨rfl, rfl⟩ ne
      · exact R.present _ _ h

theorem patchS_le (old v r n s B) : Bld.le B (patchS old v r n s B).2 :=
  Bld.le_trans (vExt_le ..) <| Bld.le_trans (vExt_le ..) <| Bld.le_trans (vShl_le ..) <| Bld.le_trans (vOr_le ..) <|
    Bld.le_trans (vExt_le ..) <| Bld.le_trans (vShl_le ..) (vOr_le ..)

theorem patchS_sound {F} {cx : Ctx} {old v r n s B u w} (h : r + n ≤ 8) (H : (patchS old v r n s B).2.Holds F cx.σ)
    (ho : old.Is cx u) (hv : v.Is cx w) : (patchS old v r n s B).1.Is cx (patch u w r n s) := by
  have H6 := (vOr_le ..).2 _ _ H
  have H5 := (vShl_le ..).2 _ _ H6
  have H4 := (vExt_le ..).2 _ _ H5
  have H3 := (vOr_le ..).2 _ _ H4
  have H2 := (vShl_le ..).2 _ _ H3
  have H1 := (vExt_le ..).2 _ _ H2
  exact vOr_sound H (vOr_sound H4 (vExt_sound H1 ho) (vShl_sound (by omega) H3 (vExt_sound H2 hv)))
    (vShl_sound (by omega) H6 (vExt_sound H5 ho))

theorem storePiece_le {rs} {sm sm' : SMem} {b k r n s v B B'} (e : storePiece rs sm b k r n s v B = some (sm', B')) :
    Bld.le B B' := by
  simp only [storePiece] at e
  cases h : Nat.beq n 8 <;> simp only [h, cond_true, cond_false] at e
  · cases h2 : restOut rs b k r n <;> simp only [h2, cond_true, cond_false] at e
    · cases h3 : v.isData <;> simp only [h3, cond_true, cond_false] at e <;> cases e
      · exact Bld.le_refl _
      · exact patchS_le ..
    · cases e; exact patchS_le ..
  · cases e; exact Bld.le_refl _

theorem oldCell_sound {cx rs m0 m} {sm : SMem} (R : Rel cx rs m0 sm m) (b k : Nat) :
    ∃ u, (sm.oldCell b k).1.Is cx u ∧ PartIs cx.β rs m b k u (sm.oldCell b k).2 := by
  have none : ∃ u, (SV.c 0).Is cx u ∧ PartIs cx.β rs m b k u allBytes :=
    ⟨0, rfl, fun _ _ j hj _ hu => absurd (mem_allBytes hj) hu⟩
  unfold oldCell
  split
  · rename_i c f e
    cases c.1.isData
    · exact none
    · exact R.bytes _ _ _ _ e
  · exact none

theorem storePiece_sound {F} {cx : Ctx} {rs m0 m m'} {sm sm' : SMem} {b k r n s v w B B'} (L : Lay cx.β rs)
    (R : Rel cx rs m0 sm m) (hn : r + n ≤ 8) (hs : s + n ≤ 8) (ha : accOk rs b (8 * k + r) n true = true)
    (U : Upd cx.β m m' b (8 * k + r) n fun j => byteOf [w] (s + j)) (hv : v.Is cx w)
    (e : storePiece rs sm b k r n s v B = some (sm', B')) (H : B'.Holds F cx.σ) : Rel cx rs m0 sm' m' := by
  simp only [storePiece] at e
  cases h : Nat.beq n 8 <;> simp only [h, cond_true, cond_false] at e
  · have keep : ∀ y ∈ rs, ∀ j, j < 8 → y.Has b (8 * k + j) → ¬ (r ≤ j ∧ j < r + n) →
        m' (addr cx.β b (8 * k + j)) = m (addr cx.β b (8 * k + j)) := by
      intro y hy j hj hh hout
      obtain ⟨x, hx, hb, h1, h2, h3⟩ := accOk_iff.1 ha
      refine U.out _ fun i hi e => ?_
      have := L.addr_inj hx hy (h3 rfl) (b := b) (o := 8 * k + r + i) ⟨hb, by omega, by omega⟩ hh e.symm
      omega
    have patched : ∀ u (unk : List Nat), (∀ y ∈ rs, ∀ j, j < 8 → y.Has b (8 * k + j) → j ∉ unk → ¬ (r ≤ j ∧ j < r + n) →
        m (addr cx.β b (8 * k + j)) = byteOf [u] j) → PartIs cx.β rs m' b k (patch u w r n s) unk := by
      intro u unk cu y hy j hj hh hu
      rw [byte_patch _ _ _ _ _ _ hn hs hj]
      split
      · have := U.inn (j - r) (by omega)
        rwa [show 8 * k + r + (j - r) = 8 * k + j by omega] at this
      · rename_i hout
        rw [keep y hy j hj hh hout, cu y hy j hj hh hu hout]
    cases h2 : restOut rs b k r n <;> simp only [h2, cond_true, cond_false] at e
    · obtain ⟨u, iu, cu⟩ := oldCell_sound R b k
      cases h3 : v.isData <;> simp only [h3, cond_true, cond_false] at e <;> cases e
      · refine storeCell_sound L R hn ha U iu fun y hy j hj hh hu => ?_
        simp only [List.mem_filter, mem_allBytes hj, true_and, Bool.or_eq_true, within_iff, List.contains_iff_mem,
          not_or] at hu
        rw [keep y hy j hj hh hu.1, cu y hy j hj hh hu.2]
      · refine storeCell_sound L R hn ha U (patchS_sound hn H iu hv) (patched u _ fun y hy j hj hh hu hout => ?_)
        refine cu y hy j hj hh fun hm => hu (List.mem_filter.2 ⟨hm, ?_⟩)
        have h4 : within r n j = false := by
          cases h5 : within r n j
          · rfl
          · exact absurd (within_iff.1 h5) hout
        have h5 : accOk rs b (8 * k + j) 1 false = true := accOk_iff.2 ⟨y, hy, hh.1, hh.2.1, hh.2.2, by simp⟩
        simp [h4, h5]
    · cases e
      exact storeCell_sound L R hn ha U (patchS_sound (u := 0) hn H rfl hv)
        (patched 0 _ fun y hy j hj hh _ hout => absurd (restOut_spec h2 hj hy hh) hout)
  · cases e
    have : n = 8 := by simpa using h
    subst this
    have : r = 0 := by omega
    subst this
    have : s = 0 := by omega
    subst this
    refine storeCell_sound (v := (v, [])) L R hn ha U hv fun y hy j hj hh _ => ?_
    simpa using U.inn j hj

theorem storeWord_le {rs} {sm sm' : SMem} {b o len v B B'} (e : storeWord rs sm b o len v B = some (sm', B')) :
    Bld.le B B' := by
  simp only [storeWord] at e
  cases h : Nat.ble (o % 8 + len) 8 <;> simp only [h, cond_true, cond_false] at e
  · split at e
    · cases e
    · rename_i h1; exact Bld.le_trans (storePiece_le h1) (storePiece_le e)
  · exact storePiece_le e

theorem storeWord_sound {F} {cx : Ctx} {rs m0 m m'} {sm sm' : SMem} {b o len v w B B'} (L : Lay cx.β rs)
    (R : Rel cx rs m0 sm m) (hl : len ≤ 8) (ha : accOk rs b o len true = true)
    (U : Upd cx.β m m' b o len fun j => byteOf [w] j) (hv : v.Is cx w)
    (e : storeWord rs sm b o len v B = some (sm', B')) (H : B'.Holds F cx.σ) : Rel cx rs m0 sm' m' := by
  have eo : 8 * (o / 8) + o % 8 = o := by omega
  simp only [storeWord] at e
  cases h : Nat.ble (o % 8 + len) 8 <;> simp only [h, cond_true, cond_false] at e
  · have h' : 8 < o % 8 + len := by
      have : ¬ (o % 8 + len ≤ 8) := by rw [← Nat.ble_eq, h]; simp
      omega
    split at e
    · cases e
    · rename_i sm1 B1 h1
      obtain ⟨U1, U2⟩ := U.split (8 - o % 8) (by omega)
      have R1 := storePiece_sound L R (by omega) (by omega) (by rw [eo]; exact accOk_sub ha (by omega) (by omega))
        (by rw [eo]; exact U1.congr fun j _ => by simp) hv h1 ((storePiece_le e).2 _ _ H)
      refine storePiece_sound L R1 (by omega) (by omega) (accOk_sub ha (by omega) (by omega)) ?_ hv e H
      rw [show 8 * (o / 8 + 1) + 0 = o + (8 - o % 8) by omega, show o % 8 + len - 8 = len - (8 - o % 8) by omega]
      exact U2
  · have h' : o % 8 + len ≤ 8 := by rw [← Nat.ble_eq]; exact h
    exact storePiece_sound L R h' (by omega) (by rw [eo]; exact ha)
      (by rw [eo]; exact U.congr fun j _ => by simp) hv e H

theorem store_le {rs b} : ∀ {l : List SV} {sm sm' : SMem} {o size B B'},
    store rs sm b o size l B = some (sm', B') → Bld.le B B' := by
  intro l
  induction l with
  | nil =>
    intro sm sm' o size B B' e
    simp only [store] at e
    cases h : Nat.beq size 0 <;> simp only [h, cond_true, cond_false] at e <;> cases e
    exact Bld.le_refl _
  | cons v l ih =>
    intro sm sm' o size B B' e
    simp only [store] at e
    cases h : Nat.beq size 0 <;> simp only [h, cond_true, cond_false] at e
    · split at e
      · cases e
      · rename_i h1; exact Bld.le_trans (storeWord_le h1) (ih e)
    · cases e; exact Bld.le_refl _

theorem upd_zero {β m m' b o g} (U : Upd β m m' b o 0 g) : m' = m :=
  funext fun a => U.out a fun _ h => absurd h (Nat.not_lt_zero _)

theorem store_upd {F} {cx : Ctx} {rs m0 m' b} (L : Lay cx.β rs) :
    ∀ {l : List SV} {ws : List W} {sm sm' : SMem} {m o size B B'}, Rel cx rs m0 sm m →
      accOk rs b o size true = true → Upd cx.β m m' b o size (byteOf ws) →
      (∀ i, (l.getD i (.c 0)).Is cx (ws.getD i 0)) →
      store rs sm b o size l B = some (sm', B') → B'.Holds F cx.σ → Rel cx rs m0 sm' m' := by
  intro l
  induction l with
  | nil =>
    intro ws sm sm' m o size B B' R _ U _ e _
    simp only [store] at e
    cases h : Nat.beq size 0 <;> simp only [h, cond_true, cond_false] at e <;> cases e
    have : size = 0 := by simpa using h
    subst this
    rw [upd_zero U]; exact R
  | cons v l ih =>
    intro ws sm sm' m o size B B' R ha U hv e H
    simp only [store] at e
    cases h : Nat.beq size 0 <;> simp only [h, cond_true, cond_false] at e
    · split at e
      · cases e
      · rename_i sm1 B1 h1
        obtain ⟨U1, U2⟩ := U.split (min 8 size) (by omega)
        have R1 := storeWord_sound (w := ws.getD 0 0) L R (by omega) (accOk_sub ha (by omega) (by omega))
          (U1.congr fun j hj => by
            have : j / 8 = 0 := by omega
            simp [byteOf, this]) (hv 0) h1 ((store_le e).2 _ _ H)
        by_cases hs : 8 ≤ size
        · rw [show min 8 size = 8 by omega] at U2 R1
          refine ih (ws := ws.tail) R1 (accOk_sub ha (by omega) (by omega)) (U2.congr fun j _ => ?_) (fun i => ?_) e H
          · have e1 : (8 + j) / 8 = j / 8 + 1 := by omega
            have e2 : (8 + j) % 8 = j % 8 := by omega
            cases ws <;> simp [byteOf, e1, e2]
          · have := hv (i + 1)
            cases ws <;> simpa using this
        · rw [show min 8 size = size by omega] at U2 R1
          rw [Nat.sub_self] at U2
          rw [← upd_zero U2] at R1
          have hz : size - 8 = 0 := by omega
          rw [hz] at e
          cases l <;> (simp only [store] at e; cases e; exact R1)
    · cases e
      have : size = 0 := by simpa using h
      subst this
      rw [upd_zero U]; exact R

theorem store_sound {F} {cx : Ctx} {rs m0 m b o size} {l : List SV} {ws : List W} {sm sm' : SMem} {B B'}
    (L : Lay cx.β rs) (R : Rel cx rs m0 sm m) (ha : accOk rs b o size true = true)
    (hv : ∀ i, (l.getD i (.c 0)).Is cx (ws.getD i 0))
    (e : store rs sm b o size l B = some (sm', B')) (H : B'.Holds F cx.σ) :
    Rel cx rs m0 sm' (m.write (addr cx.β b o) size ws) := by
  obtain ⟨x, hx, hb, h1, h2, _⟩ := accOk_iff.1 ha
  have := L.nowrap x hx
  exact store_upd L R ha ⟨fun j hj => write_in _ _ _ _ _ _ _ hj (by omega), fun a h => write_out _ _ _ _ _ _ _ h⟩ hv e H

end SMem
end Isa.Sym
