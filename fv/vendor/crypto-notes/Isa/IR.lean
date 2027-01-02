import Isa.Word
/-!
# The word-level intermediate language

A function is a straight-line, single-assignment program on words.  Nodes `0 .. nIn-1` are the
inputs; each statement defines the next node (a call defines the next `nOut` nodes, an assertion none).
The symbolic executor (`Sym`) extracts such functions from assembly; the arithmetic checker
(`Arith`) and hand proofs speak about them only.
-/
namespace Isa

inductive Atom where
  | c (v : W)
  | n (id : Nat)
  deriving DecidableEq, Repr, Inhabited

def Atom.eval (σ : Nat → W) : Atom → W
  | .c v => v
  | .n i => σ i

/-- `len` bits of `src` from bit `lo` on. -/
structure Slice where
  src : Atom
  lo : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Concatenation of slices, the first at bit 0. -/
def catNat (σ : Nat → W) : List Slice → Nat
  | [] => 0
  | s :: r => ((s.src.eval σ).toNat >>> s.lo) % 2 ^ s.len + 2 ^ s.len * catNat σ r

def catEval (σ : Nat → W) (l : List Slice) : W := BitVec.ofNat 64 (catNat σ l)

inductive Stmt where
  | op (o : Op) (a b c : Atom)
  | cat (l : List Slice)
  | sel (idx : Atom) (alts : List Atom)            -- alts[idx], 0 if out of range
  | app (f : Nat) (args : List Atom) (nOut : Nat)  -- call of function number f
  | assert (a : Atom)                              -- assumption a ≠ 0 (a path condition or a bound on an index)
  deriving DecidableEq, Repr, Inhabited

/-- Number of nodes a statement defines. -/
def Stmt.width : Stmt → Nat
  | .app _ _ k => k
  | .assert _ => 0
  | _ => 1

/-- Meanings of called functions: what they compute and what they assume. -/
structure Calls where
  fn : Nat → List W → List W
  pre : Nat → List W → Prop

/-- The valuation `σ` agrees with the statement that defines nodes from `i` on. -/
def Stmt.Sat (F : Calls) (σ : Nat → W) (i : Nat) : Stmt → Prop
  | .op o a b c => σ i = o.eval (a.eval σ) (b.eval σ) (c.eval σ)
  | .cat l => σ i = catEval σ l
  | .sel x alts => σ i = (alts.getD (x.eval σ).toNat (.c 0)).eval σ
  | .app f args k => ∀ j, j < k → σ (i + j) = (F.fn f (args.map (·.eval σ))).getD j 0
  | .assert _ => True

/-- The assumptions of a statement hold under `σ`. -/
def Stmt.Ok (F : Calls) (σ : Nat → W) : Stmt → Prop
  | .app f args _ => F.pre f (args.map (·.eval σ))
  | .assert a => a.eval σ ≠ 0
  | _ => True

def Sat (F : Calls) (σ : Nat → W) : Nat → List Stmt → Prop
  | _, [] => True
  | i, s :: r => s.Sat F σ i ∧ Sat F σ (i + s.width) r

def Ok (F : Calls) (σ : Nat → W) (l : List Stmt) : Prop := ∀ s ∈ l, s.Ok F σ

structure Fn where
  nIn : Nat
  body : List Stmt
  outs : List Atom
  deriving DecidableEq, Repr, Inhabited

/-- Executable meaning: the array of all nodes. -/
def Stmt.exec (fn : Nat → List W → List W) (v : Array W) (s : Stmt) : Array W :=
  let σ := fun i => v.getD i 0
  match s with
  | .op o a b c => v.push (o.eval (a.eval σ) (b.eval σ) (c.eval σ))
  | .cat l => v.push (catEval σ l)
  | .sel x alts => v.push ((alts.getD (x.eval σ).toNat (.c 0)).eval σ)
  | .app f args k =>
      let r := fn f (args.map (·.eval σ))
      v ++ (List.range k).map (r.getD · 0)
  | .assert _ => v

def Fn.nodes (fn : Nat → List W → List W) (f : Fn) (x : List W) : Nat → W :=
  let v := f.body.foldl (Stmt.exec fn) ((List.range f.nIn).map (x.getD · 0)).toArray
  fun i => v.getD i 0

def Fn.eval (F : Calls) (f : Fn) (x : List W) : List W := f.outs.map (·.eval (f.nodes F.fn x))

def Fn.Pre (F : Calls) (f : Fn) (x : List W) : Prop := Ok F (f.nodes F.fn x) f.body

def Atom.lt (k : Nat) : Atom → Bool
  | .c _ => true
  | .n i => i < k

def Stmt.atoms : Stmt → List Atom
  | .op _ a b c => [a, b, c]
  | .cat l => l.map (·.src)
  | .sel x alts => x :: alts
  | .app _ args _ => args
  | .assert a => [a]

/-- Every statement uses earlier nodes only. -/
def wfBody : Nat → List Stmt → Bool
  | _, [] => true
  | i, s :: r => s.atoms.all (·.lt i) && wfBody (i + s.width) r

theorem append_list (v : Array W) (l : List W) : v ++ l = v ++ l.toArray := by
  apply Array.ext'; simp

theorem Stmt.exec_size (fn : Nat → List W → List W) (v : Array W) (s : Stmt) :
    (s.exec fn v).size = v.size + s.width := by
  cases s <;> simp [Stmt.exec, Stmt.width, append_list]

theorem Stmt.exec_old (fn : Nat → List W → List W) (v : Array W) (s : Stmt) (i : Nat) (h : i < v.size) :
    (s.exec fn v).getD i 0 = v.getD i 0 := by
  cases s <;> simp [Stmt.exec, Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h,
    append_list, Array.getElem?_append_left h]

theorem foldl_exec_old (fn : Nat → List W → List W) : ∀ (l : List Stmt) (v : Array W) (i : Nat), i < v.size →
    (l.foldl (Stmt.exec fn) v).getD i 0 = v.getD i 0
  | [], _, _, _ => rfl
  | s :: r, v, i, h => by
    rw [List.foldl_cons, foldl_exec_old fn r _ i (by rw [Stmt.exec_size]; omega), Stmt.exec_old _ _ _ _ h]

theorem Atom.eval_congr {σ τ : Nat → W} {k : Nat} (h : ∀ i, i < k → σ i = τ i) {a : Atom} (ha : a.lt k = true) :
    a.eval σ = a.eval τ := by
  cases a with
  | c v => rfl
  | n i => exact h i (by simpa [Atom.lt] using ha)

theorem catNat_eq {σ τ : Nat → W} : ∀ l : List Slice, (∀ s ∈ l, s.src.eval σ = s.src.eval τ) →
    catNat σ l = catNat τ l
  | [], _ => rfl
  | s :: r, h => by
    simp only [catNat]
    rw [h s (List.mem_cons_self ..), catNat_eq r fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem Stmt.exec_sat (F : Calls) (v : Array W) (s : Stmt) (σ : Nat → W)
    (hσ : ∀ i, i < v.size + s.width → σ i = (s.exec F.fn v).getD i 0)
    (h : s.atoms.all (·.lt v.size) = true) : s.Sat F σ v.size := by
  have old : ∀ i, i < v.size → σ i = v.getD i 0 := fun i hi => by
    rw [hσ i (by omega), Stmt.exec_old _ _ _ _ hi]
  have at' : ∀ a ∈ s.atoms, a.eval σ = a.eval (fun i => v.getD i 0) := fun a ha =>
    Atom.eval_congr old (List.all_eq_true.1 h a ha)
  cases s with
  | op o a b c =>
    simp only [Stmt.Sat, Stmt.atoms, Stmt.width] at *
    rw [hσ _ (by omega), at' a (by simp), at' b (by simp), at' c (by simp)]
    simp [Stmt.exec, Array.getD_eq_getD_getElem?]
  | cat l =>
    simp only [Stmt.Sat, Stmt.atoms, Stmt.width, catEval] at *
    rw [hσ _ (by omega), catNat_eq l fun s hs => at' _ (List.mem_map_of_mem hs)]
    simp [Stmt.exec, Array.getD_eq_getD_getElem?, catEval]
  | sel x alts =>
    simp only [Stmt.Sat, Stmt.atoms, Stmt.width] at *
    rw [hσ _ (by omega), at' x (by simp)]
    have : ∀ j, (alts.getD j (.c 0)).eval σ = (alts.getD j (.c 0)).eval (fun i => v.getD i 0) := by
      intro j
      simp only [List.getD_eq_getElem?_getD]
      cases e : alts[j]? with
      | none => rfl
      | some a => exact at' a (List.mem_cons_of_mem _ (List.mem_of_getElem? e))
    rw [this]
    simp [Stmt.exec, Array.getD_eq_getD_getElem?]
  | app f args k =>
    simp only [Stmt.Sat, Stmt.atoms, Stmt.width] at *
    intro j hj
    rw [hσ _ (by omega), List.map_congr_left at']
    simp [Stmt.exec, Array.getD_eq_getD_getElem?, append_list, hj]
  | assert a => trivial

theorem foldl_exec_sat (F : Calls) : ∀ (l : List Stmt) (v : Array W), wfBody v.size l = true →
    Sat F (fun i => (l.foldl (Stmt.exec F.fn) v).getD i 0) v.size l
  | [], _, _ => trivial
  | s :: r, v, h => by
    simp only [wfBody, Bool.and_eq_true] at h
    refine ⟨Stmt.exec_sat F v s _ (fun i hi => ?_) h.1, ?_⟩
    · rw [List.foldl_cons, foldl_exec_old _ _ _ _ (by rw [Stmt.exec_size]; exact hi)]
    · have := foldl_exec_sat F r (s.exec F.fn v) (by rw [Stmt.exec_size]; exact h.2)
      rw [Stmt.exec_size] at this
      exact this

/-- The way to reason about `Fn.eval`: its nodes satisfy the equations of the body. -/
theorem Fn.nodes_sat (F : Calls) (f : Fn) (x : List W) (h : wfBody f.nIn f.body = true) :
    Sat F (f.nodes F.fn x) f.nIn f.body := by
  have := foldl_exec_sat F f.body ((List.range f.nIn).map (x.getD · 0)).toArray (by simpa using h)
  simpa [Fn.nodes] using this

theorem Fn.nodes_in (F : Calls) (f : Fn) (x : List W) (i : Nat) (h : i < f.nIn) :
    f.nodes F.fn x i = x.getD i 0 := by
  simp only [Fn.nodes]
  rw [foldl_exec_old _ _ _ _ (by simpa using h)]
  simp [Array.getD_eq_getD_getElem?, h]

end Isa
