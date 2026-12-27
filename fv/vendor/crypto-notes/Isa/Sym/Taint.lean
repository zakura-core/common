import Isa.IR
import Isa.Sym.Trie
/-!
# Public nodes

A node is public if it is a public input or is computed from public nodes and constants alone.
-/
namespace Isa.Sym

def _root_.Isa.Atom.isPub (t : Trie Unit) : Atom → Bool
  | .c _ => true
  | .n i => (t.get i).isSome

def markRange (t : Trie Unit) (i : Nat) : Nat → Trie Unit
  | 0 => t
  | k + 1 => (markRange t i k).set (i + k) ()

def pubBody (t : Trie Unit) : Nat → List Stmt → Trie Unit
  | _, [] => t
  | i, s :: r => pubBody (bif s.atoms.all (·.isPub t) then markRange t i s.width else t) (i + s.width) r

def pubInputs (nIn : Nat) : List Nat → Trie Unit
  | [] => .empty
  | i :: r => bif Nat.blt i nIn then (pubInputs nIn r).set i () else pubInputs nIn r

def pubNodes (nIn : Nat) (pub : List Nat) (body : List Stmt) : Trie Unit := pubBody (pubInputs nIn pub) nIn body

def Agree (t : Trie Unit) (σ τ : Nat → W) : Prop := ∀ i, (t.get i).isSome = true → σ i = τ i

theorem Agree.atom {t σ τ} (h : Agree t σ τ) {a : Atom} (ha : a.isPub t = true) : a.eval σ = a.eval τ := by
  cases a with
  | c v => rfl
  | n i => exact h i ha

theorem catNat_congr {σ τ : Nat → W} : ∀ l : List Slice, (∀ s ∈ l, s.src.eval σ = s.src.eval τ) → catNat σ l = catNat τ l
  | [], _ => rfl
  | s :: r, h => by
    simp only [catNat]
    rw [h s (List.mem_cons_self ..), catNat_congr r fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem markRange_get (t : Trie Unit) (i j : Nat) : ∀ k, ((markRange t i k).get j).isSome = true →
    (t.get j).isSome = true ∨ (i ≤ j ∧ j < i + k)
  | 0, h => Or.inl h
  | k + 1, h => by
    simp only [markRange, Trie.get_set] at h
    split at h
    · right; omega
    · rcases markRange_get t i j k h with h | h
      · exact Or.inl h
      · right; omega

theorem Stmt.sat_agree {F : Calls} {σ τ : Nat → W} {i : Nat} {s : Stmt} (hσ : s.Sat F σ i) (hτ : s.Sat F τ i)
    (h : ∀ a ∈ s.atoms, a.eval σ = a.eval τ) (j : Nat) (h1 : i ≤ j) (h2 : j < i + s.width) : σ j = τ j := by
  cases s with
  | op o a b c =>
    have : j = i := by simp [Stmt.width] at h2; omega
    subst this
    simp only [Stmt.Sat, Stmt.atoms] at *
    rw [hσ, hτ, h a (by simp), h b (by simp), h c (by simp)]
  | cat l =>
    have : j = i := by simp [Stmt.width] at h2; omega
    subst this
    simp only [Stmt.Sat, Stmt.atoms, catEval] at *
    rw [hσ, hτ, catNat_congr l fun s hs => h _ (List.mem_map_of_mem hs)]
  | sel x alts =>
    have : j = i := by simp [Stmt.width] at h2; omega
    subst this
    simp only [Stmt.Sat, Stmt.atoms] at *
    rw [hσ, hτ, h x (by simp)]
    simp only [List.getD_eq_getElem?_getD]
    cases e : alts[(x.eval τ).toNat]? with
    | none => rfl
    | some a => exact h a (List.mem_cons_of_mem _ (List.mem_of_getElem? e))
  | app f args k =>
    simp only [Stmt.Sat, Stmt.atoms, Stmt.width] at *
    have e : j = i + (j - i) := by omega
    rw [e, hσ _ (by omega), hτ _ (by omega), List.map_congr_left h]
  | assert a => simp [Stmt.width] at h2; omega

theorem pubBody_sound {F : Calls} {σ τ : Nat → W} : ∀ (body : List Stmt) (t : Trie Unit) (i : Nat),
    Sat F σ i body → Sat F τ i body → Agree t σ τ → Agree (pubBody t i body) σ τ
  | [], _, _, _, _, h => h
  | s :: r, t, i, hσ, hτ, h => by
    refine pubBody_sound r _ _ hσ.2 hτ.2 ?_
    cases e : s.atoms.all (·.isPub t) with
    | false => exact h
    | true =>
      intro j hj
      rcases markRange_get t i j _ hj with hj | hj
      · exact h j hj
      · exact Stmt.sat_agree hσ.1 hτ.1 (fun a ha => h.atom (List.all_eq_true.1 e a ha)) j hj.1 hj.2

theorem pubInputs_get (nIn j : Nat) : ∀ pub : List Nat, ((pubInputs nIn pub).get j).isSome = true → j ∈ pub ∧ j < nIn
  | [], h => by simp [pubInputs] at h
  | i :: r, h => by
    simp only [pubInputs] at h
    cases e : Nat.blt i nIn with
    | false => rw [e] at h; have := pubInputs_get nIn j r h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    | true =>
      rw [e] at h
      simp only [Bool.cond_true, Trie.get_set] at h
      split at h
      · subst j; exact ⟨List.mem_cons_self .., by simpa [Nat.blt_eq] using e⟩
      · have := pubInputs_get nIn j r h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- Two valuations of a word program that agree on the public inputs agree on every node that the taint pass marks public. -/
theorem pubNodes_sound {F : Calls} {σ τ : Nat → W} {nIn : Nat} {pub : List Nat} {body : List Stmt}
    (hσ : Sat F σ nIn body) (hτ : Sat F τ nIn body) (h : ∀ i ∈ pub, i < nIn → σ i = τ i)
    {a : Atom} (ha : a.isPub (pubNodes nIn pub body) = true) : a.eval σ = a.eval τ :=
  (pubBody_sound body _ _ hσ hτ fun j hj => h j (pubInputs_get nIn j pub hj).1 (pubInputs_get nIn j pub hj).2).atom ha

end Isa.Sym
