/-!
# Persistent maps from natural numbers

A binary trie by structural recursion, so that it also reduces in the kernel.
-/
namespace Isa.Sym

/-- `bif` without intermediate definitions (fewer steps in the kernel). -/
macro "kif " c:term " then " a:term " else " b:term : term => `(@Bool.casesOn (fun _ => _) $c $b $a)

theorem kif_eq {β : Sort _} (a b : β) (c : Bool) : @Bool.rec (fun _ => β) b a c = bif c then a else b := by cases c <;> rfl

inductive Trie (α : Type) where
  | nil : Trie α
  | node (v : Option α) (l r : Trie α) : Trie α
  deriving Inhabited

namespace Trie
variable {α : Type}

def empty : Trie α := nil

/-! The path of a key `k` is given by the bits of `k + 1` below the leading one.  Each function is
written twice: with recursors, which the kernel evaluates several times faster, and by pattern
matching, for the compiler; the two are proved equal. -/

def getC : Trie α → Nat → Option α
  | nil, _ => none
  | node v l r, k => bif Nat.beq k 1 then v else
      bif Nat.beq (Nat.land k 1) 0 then l.getC (Nat.shiftRight k 1) else r.getC (Nat.shiftRight k 1)

def pathC (x : Option α) : Nat → Nat → Trie α
  | 0, _ => nil
  | f + 1, k => bif Nat.beq k 1 then node x nil nil else
      bif Nat.beq (Nat.land k 1) 0 then node none (pathC x f (Nat.shiftRight k 1)) nil
      else node none nil (pathC x f (Nat.shiftRight k 1))

def setC (x : Option α) : Trie α → Nat → Trie α
  | nil, k => pathC x k k
  | node v l r, k => bif Nat.beq k 1 then node x l r else
      bif Nat.beq (Nat.land k 1) 0 then node v (setC x l (Nat.shiftRight k 1)) r
      else node v l (setC x r (Nat.shiftRight k 1))

noncomputable def getR (t : Trie α) : Nat → Option α :=
  Trie.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun v _ _ il ir k => Bool.rec
      (Nat.rec (il (Nat.shiftRight k 1)) (fun _ _ => ir (Nat.shiftRight k 1)) (Nat.land k 1)) v (Nat.beq k 1)) t

noncomputable def pathR (x : Option α) (f : Nat) : Nat → Trie α :=
  Nat.rec (motive := fun _ => Nat → Trie α) (fun _ => nil)
    (fun _ ih k => Bool.rec
      (Nat.rec (node none (ih (Nat.shiftRight k 1)) nil) (fun _ _ => node none nil (ih (Nat.shiftRight k 1)))
        (Nat.land k 1)) (node x nil nil) (Nat.beq k 1)) f

noncomputable def setR (x : Option α) (t : Trie α) : Nat → Trie α :=
  Trie.rec (motive := fun _ => Nat → Trie α) (fun k => pathR x k k)
    (fun v l r il ir k => Bool.rec
      (Nat.rec (node v (il (Nat.shiftRight k 1)) r) (fun _ _ => node v l (ir (Nat.shiftRight k 1)))
        (Nat.land k 1)) (node x l r) (Nat.beq k 1)) t

theorem rec_eq_cond {β : Type} (a b : β) (c : Bool) : (Bool.rec a b c : β) = bif c then b else a := by cases c <;> rfl

theorem rec_eq_zero {β : Type} (a b : β) (n : Nat) :
    (Nat.rec a (fun _ _ => b) n : β) = bif Nat.beq n 0 then a else b := by cases n <;> rfl

@[csimp] theorem getR_eq : @getR = @getC := by
  funext α t
  induction t with
  | nil => rfl
  | node v l r il ir => funext k; rw [getC, ← il, ← ir, ← rec_eq_cond, ← rec_eq_zero]; rfl

@[csimp] theorem pathR_eq : @pathR = @pathC := by
  funext α x f
  induction f with
  | zero => rfl
  | succ f ih => funext k; rw [pathC, ← ih, ← rec_eq_cond, ← rec_eq_zero]; rfl

@[csimp] theorem setR_eq : @setR = @setC := by
  funext α x t
  induction t with
  | nil => funext k; rw [setC, ← pathR_eq]; rfl
  | node v l r il ir => funext k; rw [setC, ← il, ← ir, ← rec_eq_cond, ← rec_eq_zero]; rfl

def get (t : Trie α) (k : Nat) : Option α := getR t (Nat.succ k)

def set (t : Trie α) (k : Nat) (x : α) : Trie α := setR (some x) t (Nat.succ k)

def erase (t : Trie α) (k : Nat) : Trie α := setR none t (Nat.succ k)

@[simp] theorem get_nil (k : Nat) : (nil : Trie α).get k = none := rfl

@[simp] theorem get_empty (k : Nat) : (empty : Trie α).get k = none := rfl

private theorem beq1 (a : Nat) : Nat.beq a 1 = decide (a = 1) := by
  by_cases h : a = 1
  · simp [h]
  · simp only [h, decide_false]; cases e : Nat.beq a 1; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h

private theorem beq0 (a : Nat) : Nat.beq (Nat.land a 1) 0 = decide (a % 2 = 0) := by
  rw [show Nat.land a 1 = a % 2 from Nat.and_one_is_mod a]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> rfl

private theorem shr1 (a : Nat) : Nat.shiftRight a 1 = a / 2 := rfl

private theorem shr1' (a : Nat) : a >>> 1 = a / 2 := rfl

theorem getC_pathC (x : Option α) : ∀ (f k j : Nat), 0 < k → k ≤ f → 0 < j →
    (pathC x f k).getC j = if j = k then x else none
  | 0, _, _, _, _, _ => by omega
  | f + 1, k, j, hk, hf, hj => by
    have ih := fun h1 h2 => getC_pathC x f (k / 2) (j / 2) h1 (by omega) h2
    simp only [pathC, beq1, beq0, shr1]
    by_cases k1 : k = 1 <;> by_cases j1 : j = 1 <;> by_cases h1 : k % 2 = 0 <;> by_cases h2 : j % 2 = 0 <;>
      simp [getC, beq1, shr1', k1, j1, h1, h2] <;>
      first | omega | (rw [ih (by omega) (by omega)]; split <;> split <;> first | rfl | omega)

theorem getC_setC (x : Option α) : ∀ (t : Trie α) (k j : Nat), 0 < k → 0 < j →
    (setC x t k).getC j = if j = k then x else t.getC j
  | nil, k, j, hk, hj => getC_pathC x k k j hk (Nat.le_refl _) hj
  | node v l r, k, j, hk, hj => by
    have il := getC_setC x l (k / 2) (j / 2)
    have ir := getC_setC x r (k / 2) (j / 2)
    simp only [setC, beq1, beq0, shr1]
    by_cases k1 : k = 1 <;> by_cases j1 : j = 1 <;> by_cases h1 : k % 2 = 0 <;> by_cases h2 : j % 2 = 0 <;>
      simp [getC, beq1, shr1', k1, j1, h1, h2] <;>
      first
        | omega
        | (rw [il (by omega) (by omega)]; split <;> split <;> first | rfl | omega)
        | (rw [ir (by omega) (by omega)]; split <;> split <;> first | rfl | omega)

theorem get_setR (x : Option α) (t : Trie α) (k j : Nat) :
    (setR x t (Nat.succ k)).get j = if j = k then x else t.get j := by
  simp only [get, getR_eq, setR_eq]
  rw [getC_setC _ _ _ _ (Nat.succ_pos _) (Nat.succ_pos _)]
  simp

@[simp] theorem get_set (t : Trie α) (k j : Nat) (x : α) :
    (t.set k x).get j = if j = k then some x else t.get j := get_setR ..

@[simp] theorem get_erase (t : Trie α) (k j : Nat) :
    (t.erase k).get j = if j = k then none else t.get j := get_setR ..

/-- Enter the elements of a list under the keys `k, k+1, ..`. -/
def setList (t : Trie α) : Nat → List α → Trie α
  | _, [] => t
  | k, x :: r => setList (t.set k x) (k + 1) r

def ofList (l : List α) : Trie α := setList nil 0 l

theorem get_setList (l : List α) : ∀ (t : Trie α) (k j : Nat),
    (t.setList k l).get j = if k ≤ j ∧ j < k + l.length then l[j - k]? else t.get j := by
  induction l with
  | nil => intro t k j; simp [setList]; omega
  | cons x r ih =>
    intro t k j
    simp only [setList, ih, get_set, List.length_cons]
    by_cases h1 : j = k
    · subst h1; simp; omega
    · by_cases h2 : k + 1 ≤ j ∧ j < k + 1 + r.length
      · have : j - k = (j - (k + 1)) + 1 := by omega
        rw [ite_eq_left h2, ite_eq_left (by omega), this]; simp
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]

@[simp] theorem get_ofList (l : List α) (j : Nat) : (ofList l).get j = l[j]? := by
  simp only [ofList, get_setList, get_nil]
  split
  · simp
  · rw [List.getElem?_eq_none (by omega)]

end Trie
end Isa.Sym
