import Isa.Run
import Isa.Sym.Trie
import Isa.Sym.Slices
/-!
# Symbolic values and the builder of word programs

`mkOp` and `mkSel` apply an operation to symbolic values, simplifying where they can and adding
statements to the program under construction where they can't.  The proofs are in `ValueSound.lean`.
-/
namespace Isa.Sym

inductive SV where
  | c (v : W)
  | p (base : Nat) (off : W)
  | code (i : Nat)
  | cp (i : Nat) (off : W)               -- an address inside the code
  | pass (i : Nat)                       -- an input that is only moved
  | n (id : Nat)
  | cat (l : List Slice)
  | lazy (o : Op) (a b c : List Slice)   -- an operation that has not been added to the program yet
  | poison                               -- nothing is known
  deriving DecidableEq, Repr, Inhabited

/-- Code addresses, bases and nodes. -/
structure Ctx where
  env : Core.Env
  β : Nat → W
  σ : Nat → W
  π : Nat → W

def SV.Is (x : Ctx) : SV → W → Prop
  | .c v, w => w = v
  | .p b o, w => w = x.β b + o
  | .code i, w => w = x.env.sym (.code i)
  | .cp i o, w => w = x.env.sym (.code i) + o
  | .pass i, w => w = x.π i
  | .n i, w => w = x.σ i
  | .cat l, w => w = catEval x.σ l
  | .lazy o a b d, w => w = o.eval (catEval x.σ a) (catEval x.σ b) (catEval x.σ d)
  | .poison, _ => True

def SV.ofAtom : Atom → SV
  | .c v => .c v
  | .n i => .n i

/-- What is known of the bases: base, modulus, residue. -/
abbrev Aligns := List (Nat × Nat × Nat)

def Aligns.Ok (k : Aligns) (β : Nat → W) : Prop := ∀ a ∈ k, (β a.1).toNat % a.2.1 = a.2.2

/-- The address `β b + o` modulo `m` (a divisor of 2^64), if the alignment of the base fixes it. -/
def residue (k : Aligns) (b : Nat) (o : W) (m : Nat) : Option Nat :=
  bif Nat.beq (2 ^ 64 % m) 0 then
    (k.find? fun a => Nat.beq a.1 b && Nat.beq (a.2.1 % m) 0).map fun a => (a.2.2 + o.toNat) % m
  else none

def residueOk (k : Aligns) (b : Nat) (o : W) (m r : Nat) : Bool :=
  (Nat.beq m 1 && Nat.beq r 0) ||
  match residue k b o m with
  | some r' => Nat.beq r' r
  | none => false

def alignOk (k : Aligns) (b : Nat) (o : W) (m : Nat) : Bool := residueOk k b o m 0

/-! ## The builder -/

/-- Operations whose value is 0 or 1 (flags); they are added to the program only when they are read. -/
def _root_.Isa.Op.isLazy : Op → Bool
  | .carry _ | .borrow _ | .ovfAdd _ | .ovfSub _ | .eqz | .ltu | .lts => true
  | _ => false

def _root_.Isa.Stmt.isFlag : Stmt → Bool
  | .op o _ _ _ => o.isLazy
  | _ => false

def Chain (base : Nat) : List (Nat × Stmt) → Nat → Prop
  | [], next => next = base
  | (i, s) :: r, next => next = i + s.width ∧ Chain base r i

structure Inv (base next : Nat) (rev : List (Nat × Stmt)) (memo : Trie (List (Nat × Stmt))) (flags : Trie Stmt) : Prop where
  chain : Chain base rev next
  memo : ∀ k, ∀ e ∈ (memo.get k).getD [], e ∈ rev
  flags : ∀ i s, flags.get i = some s → (i, s) ∈ rev

theorem Inv.add {base next rev memo flags} (h : Inv base next rev memo flags) (s : Stmt) (k : Nat) (m f : Bool) :
    Inv base (Nat.add next s.width) ((next, s) :: rev)
      (kif m then memo.set k ((next, s) :: (memo.get k).getD []) else memo) (kif f then flags.set next s else flags) where
  chain := ⟨rfl, h.chain⟩
  memo k' e he := by
    cases m
    · exact List.mem_cons_of_mem _ (h.memo k' e he)
    · dsimp only at he
      rw [Trie.get_set] at he
      split at he
      · rcases List.mem_cons.1 he with he | he
        · exact he ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h.memo k e he)
      · exact List.mem_cons_of_mem _ (h.memo k' e he)
  flags i t e := by
    cases f
    · exact List.mem_cons_of_mem _ (h.flags i t e)
    · dsimp only at e
      rw [Trie.get_set] at e
      split at e
      · cases e; subst i; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h.flags i t e)

/-- A program under construction: statements with their node numbers, newest first; a table for
finding a statement that is there already; the statements of flags.  `want` lists, in order, the nodes
to be entered in the table (`none`: all), and `hits` records the nodes that were found in it: a
first run tells a second one what is worth entering. -/
structure Bld where
  base : Nat
  next : Nat
  rev : List (Nat × Stmt)
  memo : Trie (List (Nat × Stmt))
  flags : Trie Stmt
  want : Option (List Nat)
  hits : List Nat
  inv : Inv base next rev memo flags

def Bld.init (nIn : Nat) (want : Option (List Nat) := none) : Bld :=
  ⟨nIn, nIn, [], .nil, .nil, want, [], rfl, by intro k e h; simp at h, by intro i s e; simp at e⟩

def Bld.body (b : Bld) : List Stmt := (b.rev.map (·.2)).reverse

/-- Add a statement; its nodes start at `b.next`. -/
def Bld.push (b : Bld) (s : Stmt) : Bld :=
  match b with
  | ⟨base, next, rev, memo, flags, want, hits, h⟩ =>
    ⟨base, Nat.add next s.width, (next, s) :: rev, memo, flags, want, hits, h.add s 0 false false⟩

/-- Add a statement, and enter it in the table under `k` if `m`. -/
def Bld.add (b : Bld) (s : Stmt) (k : Nat) (m : Bool) (w : Option (List Nat)) : Nat × Bld :=
  match b with
  | ⟨base, next, rev, memo, flags, _, hits, h⟩ =>
    kif s.isFlag then
      (next, ⟨base, Nat.add next s.width, (next, s) :: rev,
        kif m then memo.set k ((next, s) :: (memo.get k).getD []) else memo, flags.set next s, w, hits, h.add s k m true⟩)
    else
      (next, ⟨base, Nat.add next s.width, (next, s) :: rev,
        kif m then memo.set k ((next, s) :: (memo.get k).getD []) else memo, flags, w, hits, h.add s k m false⟩)

def Bld.hit (b : Bld) (i : Nat) : Bld :=
  match b with
  | ⟨base, next, rev, memo, flags, want, hits, h⟩ => ⟨base, next, rev, memo, flags, want, i :: hits, h⟩

def _root_.Isa.Atom.hash : Atom → Nat
  | .c v => v.toNat
  | .n i => i

noncomputable def hashSlices (l : List Slice) : Nat :=
  List.rec 11 (fun s _ ih =>
    Nat.mod (Nat.add (Nat.add s.src.hash (Nat.mul 67 s.lo)) (Nat.add (Nat.mul 4099 s.len) (Nat.mul 131 ih))) 16381) l

def hashSlicesC : List Slice → Nat
  | [] => 11
  | s :: r =>
    Nat.mod (Nat.add (Nat.add s.src.hash (Nat.mul 67 s.lo)) (Nat.add (Nat.mul 4099 s.len) (Nat.mul 131 (hashSlicesC r)))) 16381

@[csimp] theorem hashSlices_eq : @hashSlices = @hashSlicesC := by
  funext l; induction l with
  | nil => rfl
  | cons s r ih => rw [hashSlicesC, ← ih]; rfl

def _root_.Isa.Stmt.hash : Stmt → Nat
  | .op o a b c =>
      Nat.mod (Nat.add (Nat.add o.ctorIdx (Nat.mul 37 a.hash)) (Nat.add (Nat.mul 1021 b.hash) (Nat.mul 31337 c.hash))) 16381
  | .cat l => hashSlices l
  | .sel x l => l.foldr (fun a h => (a.hash + 131 * h) % 16381) x.hash
  | .app f l _ => l.foldr (fun a h => (a.hash + 131 * h) % 16381) f
  | .assert _ => 0

def _root_.Isa.Atom.same : Atom → Atom → Bool
  | .n i, .n j => Nat.beq i j
  | .c u, .c v => Nat.beq u.toNat v.toNat
  | _, _ => false

def _root_.Isa.Slice.same (s t : Slice) : Bool :=
  kif s.src.same t.src then kif Nat.beq s.lo t.lo then Nat.beq s.len t.len else false else false

noncomputable def sameSlices (l : List Slice) : List Slice → Bool :=
  List.rec (fun r => r.isEmpty)
    (fun s _ ih r => List.casesOn r false fun t r => kif s.same t then ih r else false) l

def sameSlicesC : List Slice → List Slice → Bool
  | [], r => r.isEmpty
  | _ :: _, [] => false
  | s :: l, t :: r => kif s.same t then sameSlicesC l r else false

@[csimp] theorem sameSlices_eq : @sameSlices = @sameSlicesC := by
  funext l; induction l with
  | nil => rfl
  | cons s r ih => funext t; cases t; rfl; rw [sameSlicesC, ← ih]; rfl

def sameAtoms : List Atom → List Atom → Bool
  | [], [] => true
  | s :: l, t :: r => s.same t && sameAtoms l r
  | _, _ => false

def _root_.Isa.Stmt.same : Stmt → Stmt → Bool
  | .op o a b c, .op o' a' b' c' =>
      kif a.same a' then kif b.same b' then kif c.same c' then decide (o = o') else false else false else false
  | .cat l, .cat r => sameSlices l r
  | .sel x l, .sel y r => x.same y && sameAtoms l r
  | .app f l k, .app g r m => Nat.beq f g && Nat.beq k m && sameAtoms l r
  | _, _ => false

noncomputable def findStmt (s : Stmt) (l : List (Nat × Stmt)) : Option Nat :=
  List.rec none (fun e _ ih => kif s.same e.2 then some e.1 else ih) l

def findStmtC (s : Stmt) : List (Nat × Stmt) → Option Nat
  | [] => none
  | e :: r => kif s.same e.2 then some e.1 else findStmtC s r

@[csimp] theorem findStmt_eq : @findStmt = @findStmtC := by
  funext s l; induction l with
  | nil => rfl
  | cons e r ih => rw [findStmtC, ← ih]; rfl

def Bld.fresh (b : Bld) (s : Stmt) (k : Nat) : Nat × Bld :=
  match b.want with
  | none => b.add s k true none
  | some [] => b.add s k false (some [])
  | some (i :: r) => kif Nat.beq i b.next then b.add s k true (some r) else b.add s k false (some (i :: r))

def Bld.lookup (b : Bld) (s : Stmt) (k : Nat) : Nat × Bld :=
  match findStmt s ((b.memo.get k).getD []) with
  | some i => (i, b.hit i)
  | none => b.fresh s k

/-- The node of a statement: that of an equal earlier one, or a new one. -/
def Bld.node (b : Bld) (s : Stmt) : Nat × Bld :=
  match b.rev with
  | [] => b.lookup s s.hash
  | e :: _ => kif s.same e.2 then (e.1, b) else b.lookup s s.hash

def Bld.Holds (F : Calls) (σ : Nat → W) (b : Bld) : Prop := ∀ e ∈ b.rev, e.2.Sat F σ e.1 ∧ e.2.Ok F σ

/-- `b'` extends `b`. -/
def Bld.le (b b' : Bld) : Prop := b'.base = b.base ∧ ∀ F σ, b'.Holds F σ → b.Holds F σ

/-! ## From slices to values and atoms -/

/-- The value of a normalised list. -/
def isWhole (s : Slice) : Bool := kif Nat.beq s.len 64 then Nat.beq s.lo 0 else false

def ofOne (s : Slice) : SV :=
  match s.src with
  | .c v => kif isWhole s then .c v else .c (BitVec.ofNat 64 (s.nat v))
  | .n i => kif isWhole s then .n i else .cat [s]

def ofNorm : List Slice → SV
  | [] => .c 0
  | [s] => ofOne s
  | l => .cat l

def ofSlices (l : List Slice) : SV := ofNorm (norm l)

/-- The list is the one bit of a flag. -/
def flag? (l : List Slice) (b : Bld) : Option Nat :=
  match l with
  | [⟨.n i, lo, len⟩] =>
      kif Nat.beq len 1 then kif Nat.beq lo 0 then kif (b.flags.get i).any Stmt.isFlag then some i else none else none else none
  | _ => none

def emitNew (l : List Slice) (b : Bld) : Atom × Bld :=
  match flag? l b with
  | some i => (.n i, b)
  | none =>
    match b.node (.cat l) with
    | (i, b) => (.n i, b)

def emitCat (l : List Slice) (b : Bld) : Atom × Bld :=
  match ofNorm l with
  | .c v => (.c v, b)
  | .n i => (.n i, b)
  | _ => emitNew l b

def _root_.Isa.Op.comm : Op → Bool
  | .add | .mul | .umulh | .smulh | .adc | .carry _ | .ovfAdd _ | .and | .or | .xor
  | .mul52lo | .mul52hi | .mul32u | .mul32s => true
  | _ => false

/-- Order of the arguments of commutative operations: nodes by number, constants last. -/
def _root_.Isa.Atom.after : Atom → Atom → Bool
  | .c _, .n _ => true
  | .n i, .n j => Nat.blt j i
  | _, _ => false

def emitOp (o : Op) (x y z : List Slice) (b : Bld) : Nat × Bld :=
  match emitCat x b with
  | (x, b) =>
    match emitCat y b with
    | (y, b) =>
      match emitCat z b with
      | (z, b) => kif (kif x.after y then o.comm else false) then b.node (.op o y x z) else b.node (.op o x y z)

/-- A data value as slices (`none` for addresses and poison). -/
def SV.slices (v : SV) (b : Bld) : Option (List Slice × Bld) :=
  match v with
  | .c w => some (whole (.c w), b)
  | .n i => some (whole (.n i), b)
  | .cat l => some (l, b)
  | .lazy o x y z => let r := emitOp o x y z b; some (bif o.isLazy then [⟨.n r.1, 0, 1⟩] else whole (.n r.1), r.2)
  | _ => none

/-- A data value as an atom (`none` for addresses and poison). -/
def toAtom (v : SV) (b : Bld) : Option (Atom × Bld) :=
  match v with
  | .c w => some (.c w, b)
  | .n i => some (.n i, b)
  | .cat l => some (emitCat l b)
  | .lazy o x y z => let r := emitOp o x y z b; some (.n r.1, r.2)
  | _ => none

/-- Add a delayed operation to the program. -/
def force (v : SV) (b : Bld) : SV × Bld :=
  match v with
  | .lazy o x y z => let r := emitOp o x y z b; (bif o.isLazy then .cat [⟨.n r.1, 0, 1⟩] else .n r.1, r.2)
  | _ => (v, b)

def toAtoms : List SV → Bld → Option (List Atom × Bld)
  | [], b => some ([], b)
  | v :: r, b =>
    match toAtom v b with
    | none => none
    | some (a, b) =>
      match toAtoms r b with
      | none => none
      | some (l, b) => some (a :: l, b)

/-! ## Operations -/

/-- How many low bits of each argument an operation reads (0: the argument is ignored). -/
def _root_.Isa.Op.reads : Op → Nat × Nat × Nat
  | .adc | .sbb => (64, 64, 1)
  | .carry w | .borrow w | .ovfAdd w | .ovfSub w => (min w 64, min w 64, 1)
  | .ext _ _ | .eqz | .lzcnt | .tzcnt | .popcnt => (64, 0, 0)
  | .sext w => (min w 64, 0, 0)
  | .mul52lo | .mul52hi => (52, 52, 0)
  | .mul32u | .mul32s => (32, 32, 0)
  | .add | .sub | .mul | .umulh | .smulh | .and | .or | .xor | .shl | .shr | .sar | .rol
  | .ltu | .lts | .pdep | .pext => (64, 64, 0)
  | _ => (64, 64, 64)

/-- An argument of which `w` bits are read, in a canonical form. -/
def lowGen (l : List Slice) (w : Nat) : List Slice :=
  match norm (fit l w) with
  | [⟨.n i, lo, k⟩] => kif Nat.beq lo 0 then kif Nat.beq k w then whole (.n i) else [⟨.n i, lo, k⟩] else [⟨.n i, lo, k⟩]
  | r => r

def low (l : List Slice) (w : Nat) : List Slice :=
  kif Nat.beq w 64 then l else
  match l with
  | [⟨.n i, lo, k⟩] => kif Nat.beq lo 0 then kif Nat.ble w k then whole (.n i) else l else lowGen l w
  | _ => lowGen l w

def arg (v : SV) (w : Nat) (b : Bld) : Option (List Slice × Bld) :=
  kif Nat.beq w 0 then some ([], b) else
  match v.slices b with
  | none => none
  | some (l, b) => some (low l w, b)

def const? (l : List Slice) : Option W :=
  match ofNorm l with
  | .c v => some v
  | _ => none

def isZero (l : List Slice) : Bool :=
  match const? l with
  | some v => Nat.beq v.toNat 0
  | none => false

/-- A mask that is one run of ones: position and length. -/
def mask? (m : W) : Option (Nat × Nat) :=
  let x := m.toNat
  let lo := Nat.log2 (Nat.xor x (Nat.sub x 1))
  let len := Nat.sub (Nat.succ (Nat.log2 x)) lo
  kif Nat.beq x (Nat.mul (Nat.pow 2 lo) (Nat.sub (Nat.pow 2 len) 1)) then
    kif Nat.ble (Nat.add lo len) 64 then some (lo, len) else none
  else none

def hasOne : List Slice → Bool
  | [] => false
  | s :: r => (match s.src with | .c v => !Nat.beq (s.nat v) 0 | .n _ => false) || hasOne r

inductive Simp where
  | val (l : List Slice)                    -- the result
  | op (o : Op) (x y z : List Slice)        -- an equal operation

def tryTern (full : Bool) (imm : Nat) (x y z : List Slice) (o : Op) (z' : List Slice) : Simp :=
  match ternSlices full imm x y z with
  | some l => .val l
  | none => .op o x y z'

/-- The union of values that lie side by side. -/
def beside (x y : List Slice) : Option (List Slice) :=
  match above x y with
  | some l => some l
  | none => above y x

def simpAdd (x y : List Slice) : Simp :=
  bif isZero y then .val x else bif isZero x then .val y else
  match beside x y with
  | some l => .val l
  | none => .op .add x y []

def simpSub (x y : List Slice) : Simp :=
  bif isZero y then .val x else bif sameSlices x y then .val [] else .op .sub x y []

def shlS (x : List Slice) (k : Nat) : List Slice := zeros k :: fit x (Nat.sub 64 k)
def extS (x : List Slice) (lo len : Nat) : List Slice := fit (skip x lo) (kif Nat.ble len (Nat.sub 64 lo) then len else Nat.sub 64 lo)

/-- Simplification of an operation on data that is not all constant. -/
def simp (o : Op) (x y z : List Slice) : Simp :=
  match o with
  | .add => simpAdd x y
  | .sub => simpSub x y
  | .adc => bif isZero z then simpAdd x y else .op o x y z
  | .sbb => bif isZero z then simpSub x y else bif sameSlices x y then .op o [] [] z else .op o x y z
  | .mul =>
      bif isZero x || isZero y then .val [] else
      match (const? y).bind mask?, (const? x).bind mask? with
      | some (k, 1), _ => .val (shlS x k)
      | _, some (k, 1) => .val (shlS y k)
      | _, _ => .op o x y z
  | .umulh | .smulh | .mul52lo | .mul52hi | .mul32u | .mul32s =>
      bif isZero x || isZero y then .val [] else .op o x y z
  | .carry w =>
      bif Nat.blt 0 w && ((isZero x && isZero y) || (isZero z && (isZero x || isZero y))) then .val [] else .op o x y z
  | .borrow _ =>
      bif isZero y && isZero z then .val [] else bif sameSlices x y then .val (fit z 1) else .op o x y z
  | .and => tryTern false 0xc0 x y [] o []
  | .or => tryTern false 0xfc x y [] o []
  | .xor => tryTern false 0x3c x y [] o []
  | .tern i => tryTern true i x y z o z
  | .shl =>
      match const? y with
      | some k => bif Nat.blt k.toNat 64 then .val (shlS x k.toNat) else .val []
      | none => bif isZero x then .val [] else .op o x y z
  | .shr =>
      match const? y with
      | some k => .val (extS x k.toNat 64)
      | none => bif isZero x then .val [] else .op o x y z
  | .sar =>
      bif isZero y then .val x else
      match const? y with
      | some k => bif isZero (norm (extS x 63 1)) then .val (extS x k.toNat 64) else .op o x y z
      | none => .op o x y z
  | .rol =>
      match const? y with
      | some k => .val (extS x (64 - k.toNat % 64) (k.toNat % 64) ++ fit x (64 - k.toNat % 64))
      | none => .op o x y z
  | .ext lo len => .val (extS x lo len)
  | .sext w =>
      bif Nat.beq w 64 then .val x else
      bif Nat.blt 0 w && Nat.blt w 64 && isZero (norm (extS x (w - 1) 1)) then .val (fit x w) else .op o x y z
  | .eqz => bif hasOne (fit x 64) then .val [] else .op o x y z
  | .ltu => bif isZero y then .val [] else .op o x y z
  | .mux => bif sameSlices y z then .val y else bif hasOne (fit x 64) then .val y else .op o x y z
  | .pdep =>
      match (const? y).bind mask? with
      | some (lo, len) => .val (zeros lo :: fit x len)
      | none => .op o x y z
  | .pext =>
      match (const? y).bind mask? with
      | some (lo, len) => .val (extS x lo len)
      | none => .op o x y z
  | _ => .op o x y z

def mkData (o : Op) (x y z : List Slice) (b : Bld) : SV × Bld :=
  match const? x, const? y, const? z with
  | some u, some v, some w => (.c (o.eval u v w), b)
  | _, _, _ =>
    match simp o x y z with
    | .val l => (ofSlices l, b)
    | .op o x y z => bif o.isLazy then (.lazy o x y z, b) else let r := emitOp o x y z b; (.n r.1, r.2)

def cpOf (i : Nat) (o : W) : SV := bif Nat.beq o.toNat 0 then .code i else .cp i o

/-- Operations on addresses inside the code. -/
def mkCp (o : Op) (x y : SV) : SV :=
  match o, x, y with
  | .add, .code i, .c v | .add, .c v, .code i => cpOf i v
  | .add, .cp i f, .c v | .add, .c v, .cp i f => cpOf i (f + v)
  | .sub, .code i, .c v => cpOf i (0 - v)
  | .sub, .cp i f, .c v => cpOf i (f - v)
  | .sub, .cp i f, .cp j g => bif Nat.beq i j then .c (f - g) else .poison
  | .sub, .cp i f, .code j => bif Nat.beq i j then .c f else .poison
  | .sub, .code i, .cp j g => bif Nat.beq i j then .c (0 - g) else .poison
  | .sub, .code i, .code j => bif Nat.beq i j then .c 0 else .poison
  | .ext lo len, .cp i f, _ => bif Nat.beq lo 0 && Nat.ble 64 len then .cp i f else .poison
  | _, _, _ => .poison

/-- Operations in which an address takes part. -/
def mkPtr (k : Aligns) (o : Op) (x y z : SV) : SV :=
  match o, x, y, z with
  | .add, .p b f, .c v, _ => .p b (f + v)
  | .add, .c v, .p b f, _ => .p b (f + v)
  | .adc, .p b f, .c v, .c w => .p b (f + v + (w &&& 1))
  | .sub, .p b f, .c v, _ => .p b (f - v)
  | .sub, .p b f, .p b' f', _ => bif Nat.beq b b' then .c (f - f') else .poison
  | .xor, .p b f, .p b' f', _ => bif Nat.beq b b' && Nat.beq f.toNat f'.toNat then .c 0 else .poison
  | .and, .p b f, .c v, _ =>
      match mask? v with
      | some (lo, len) =>
        bif Nat.beq (lo + len) 64 then
          match residue k b f (2 ^ lo) with
          | some r => .p b (f - BitVec.ofNat 64 r)
          | none => .poison
        else
          match residue k b f (2 ^ (lo + len)) with
          | some r => .c (BitVec.ofNat 64 r &&& v)
          | none => .poison
      | none => .poison
  | .ext lo len, .p b f, _, _ =>
      bif Nat.beq lo 0 && Nat.ble 64 len then .p b f else
      match residue k b f (2 ^ (lo + len)) with
      | some r => .c (W.ext (BitVec.ofNat 64 r) lo len)
      | none => .poison
  | .ext lo len, .code i, _, _ => bif Nat.beq lo 0 && Nat.ble 64 len then .code i else .poison
  | .ext lo len, .pass i, _, _ => bif Nat.beq lo 0 && Nat.ble 64 len then .pass i else .poison
  | .and, _, .c v, _ | .and, .c v, _, _ => bif Nat.beq v.toNat 0 then .c 0 else .poison
  | .tern i, _, _, _ => bif Nat.beq i 0 then .c 0 else bif Nat.beq i 255 then .c (-1) else .poison
  | _, _, _, _ => mkCp o x y

/-- Operations with a neutral element, on values that may only be moved. -/
def mkMove (k : Aligns) (o : Op) (x y z : SV) : SV :=
  match o, x, y with
  | .add, _, .c v | .sub, _, .c v | .or, _, .c v | .xor, _, .c v | .shl, _, .c v | .shr, _, .c v | .rol, _, .c v =>
      bif Nat.beq v.toNat 0 then x else mkPtr k o x y z
  | .add, .c v, _ | .or, .c v, _ | .xor, .c v, _ => bif Nat.beq v.toNat 0 then y else mkPtr k o x y z
  | _, _, _ => mkPtr k o x y z

def mkGen (k : Aligns) (o : Op) (x y z : SV) (b : Bld) : SV × Bld :=
  match arg x o.reads.1 b with
  | none => (mkMove k o x y z, b)
  | some (x', b) =>
    match arg y o.reads.2.1 b with
    | none => (mkMove k o x y z, b)
    | some (y', b) =>
      match arg z o.reads.2.2 b with
      | none => (mkMove k o x y z, b)
      | some (z', b) => mkData o x' y' z' b

/-! ### Short ways for the most frequent cases -/

def nodeV (s : Stmt) (b : Bld) : SV × Bld :=
  match b.node s with
  | (i, b) => (.n i, b)

/-- A commutative operation on two nodes. -/
def nodeC (o : Op) (i j : Nat) (z : Atom) (b : Bld) : SV × Bld :=
  kif Nat.blt j i then nodeV (.op o (.n j) (.n i) z) b else nodeV (.op o (.n i) (.n j) z) b

/-- A node whose low `w` bits are those of a value that is not constant. -/
def nodeOf (v : SV) (w : Nat) (b : Bld) : Option (Nat × Bld) :=
  match v with
  | .n i => some (i, b)
  | .cat l =>
    match emitCat (low l w) b with
    | (.n i, b) => some (i, b)
    | _ => none
  | _ => none

/-- `f` on the nodes of two values, else `g`. -/
def onNodes (x y : SV) (w : Nat) (b : Bld) (f : Nat → Nat → Bld → SV × Bld) (g : Unit → SV × Bld) : SV × Bld :=
  match nodeOf x w b with
  | none => g ()
  | some (i, b) =>
    match nodeOf y w b with
    | none => g ()
    | some (j, b) => f i j b

/-- A commutative operation that reads `w` bits of two arguments. -/
def mkComm (k : Aligns) (o : Op) (w : Nat) (x y z : SV) (b : Bld) : SV × Bld :=
  onNodes x y w b (fun i j b => nodeC o i j (.c 0) b) fun _ => mkGen k o x y z b

def mkAdd (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .p a f, .c v => (.p a (BitVec.add f v), b)
  | .c u, .c v => (.c (BitVec.add u v), b)
  | .n i, .c v => kif Nat.beq v.toNat 0 then (.n i, b) else nodeV (.op .add (.n i) (.c v) (.c 0)) b
  | .c v, .n i => kif Nat.beq v.toNat 0 then (.n i, b) else nodeV (.op .add (.n i) (.c v) (.c 0)) b
  | .cat l, .cat r =>
    match beside l r with
    | some t => (ofSlices t, b)
    | none => mkComm k .add 64 x y z b
  | _, _ => mkComm k .add 64 x y z b

def mkSub (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .p a f, .c v => (.p a (f - v), b)
  | .c u, .c v => (.c (u - v), b)
  | .n i, .c v => kif Nat.beq v.toNat 0 then (.n i, b) else nodeV (.op .sub (.n i) (.c v) (.c 0)) b
  | .c v, .n i => nodeV (.op .sub (.c v) (.n i) (.c 0)) b
  | _, _ =>
    onNodes x y 64 b (fun i j b => kif Nat.beq i j then (.c 0, b) else nodeV (.op .sub (.n i) (.n j) (.c 0)) b)
      fun _ => mkGen k .sub x y z b

def mkAdc (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y, z with
  | .n i, .n j, .lazy o u v w =>
      match emitOp o u v w b with
      | (f, b) => nodeC .adc i j (.n f) b
  | .n i, .c t, .lazy o u v w =>
      match emitOp o u v w b with
      | (f, b) => nodeV (.op .adc (.n i) (.c t) (.n f)) b
  | .n i, .n j, .c v => kif Nat.beq v.toNat 0 then nodeC .add i j (.c 0) b else mkGen k .adc x y z b
  | _, _, _ => mkGen k .adc x y z b

def mkSbb (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y, z with
  | .n i, .n j, .lazy o u v w =>
      kif Nat.beq i j then mkGen k .sbb x y z b else
      match emitOp o u v w b with
      | (f, b) => nodeV (.op .sbb (.n i) (.n j) (.n f)) b
  | _, _, _ => mkGen k .sbb x y z b

/-- Carries, borrows and overflows of two different nodes. -/
def mkFlag (k : Aligns) (o : Op) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y, z with
  | .n i, .n j, .c v =>
      kif Nat.beq i j then mkGen k o x y z b else
      kif Nat.beq v.toNat 0 then (.lazy o (whole (.n i)) (whole (.n j)) [], b) else mkGen k o x y z b
  | .n i, .n j, .lazy o' u v t =>
      kif Nat.beq i j then mkGen k o x y z b else
      match emitOp o' u v t b with
      | (f, b) => (.lazy o (whole (.n i)) (whole (.n j)) (whole (.n f)), b)
  | _, _, _ => mkGen k o x y z b

def mkEqz (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x with
  | .n i => (.lazy .eqz (whole (.n i)) [] [], b)
  | _ => mkGen k .eqz x y z b

def andMask (l : List Slice) (v : W) (b : Bld) (g : Unit → SV × Bld) : SV × Bld :=
  match mask? v with
  | some (lo, len) => (ofSlices (zeros lo :: extS l lo len), b)
  | none => g ()

def mkAnd (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .n i, .c v => andMask (whole (.n i)) v b fun _ => mkGen k .and x y z b
  | .c v, .n i => andMask (whole (.n i)) v b fun _ => mkGen k .and x y z b
  | .cat l, .c v => andMask l v b fun _ => mkGen k .and x y z b
  | .c v, .cat l => andMask l v b fun _ => mkGen k .and x y z b
  | .n i, .n j => kif Nat.beq i j then (.n i, b) else nodeC .and i j (.c 0) b
  | _, _ => mkGen k .and x y z b

def mkOr (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .cat l, .cat r =>
    match beside l r with
    | some t => (ofSlices t, b)
    | none => mkGen k .or x y z b
  | .n i, .n j => kif Nat.beq i j then (.n i, b) else nodeC .or i j (.c 0) b
  | .c v, _ => kif Nat.beq v.toNat 0 then (y, b) else mkGen k .or x y z b
  | _, .c v => kif Nat.beq v.toNat 0 then (x, b) else mkGen k .or x y z b
  | _, _ => mkGen k .or x y z b

def mkXor (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .n i, .n j => kif Nat.beq i j then (.c 0, b) else nodeC .xor i j (.c 0) b
  | .c u, .c v => (.c (BitVec.xor u v), b)
  | _, _ => mkGen k .xor x y z b

def mkShr (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .n i, .c v => (ofSlices [⟨.n i, v.toNat, Nat.sub 64 v.toNat⟩], b)
  | .cat l, .c v => (ofSlices (extS l v.toNat 64), b)
  | _, _ => mkGen k .shr x y z b

def mkShl (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .n i, .c v =>
      kif Nat.blt v.toNat 64 then (ofSlices [zeros v.toNat, ⟨.n i, 0, Nat.sub 64 v.toNat⟩], b) else (.c 0, b)
  | .cat l, .c v => kif Nat.blt v.toNat 64 then (ofSlices (shlS l v.toNat), b) else (.c 0, b)
  | _, _ => mkGen k .shl x y z b

def mkExt (k : Aligns) (lo len : Nat) (x y z : SV) (b : Bld) : SV × Bld :=
  match x with
  | .n i => (ofSlices (extS (whole (.n i)) lo len), b)
  | .cat l => (ofSlices (extS l lo len), b)
  | .c v => (.c (W.ext v lo len), b)
  | _ => mkGen k (.ext lo len) x y z b

/-- The complement of the complement of one bit is the bit: AArch64 code (`A64.flagNot`) writes the borrow of a
subtraction as the complement of the carry flag C. -/
def oneBitLtu (s : Slice) (c : List Slice) (v : W) : Bool :=
  Nat.beq s.len 1 && Nat.beq v.toNat 1 && (match const? c with | some u => Nat.beq u.toNat 1 | none => false)

def mkLtu (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x, y with
  | .lazy .ltu [s] c _, .c v => kif oneBitLtu s c v then (ofSlices [s], b) else mkGen k .ltu x y z b
  | _, _ => mkGen k .ltu x y z b

def mkMux (k : Aligns) (x y z : SV) (b : Bld) : SV × Bld :=
  match x with
  | .c v => kif Nat.beq v.toNat 0 then (z, b) else (y, b)
  | .lazy .eqz a _ _ => mkGen k .mux (.cat a) z y b
  | _ => mkGen k .mux x y z b

/-- The function for an operation (the alternatives have no free variables: cheap for the kernel). -/
def route : Op → Aligns → SV → SV → SV → Bld → SV × Bld
  | .add => mkAdd
  | .sub => mkSub
  | .mul => (mkComm · .mul 64)
  | .umulh => (mkComm · .umulh 64)
  | .smulh => (mkComm · .smulh 64)
  | .mul52lo => (mkComm · .mul52lo 52)
  | .mul52hi => (mkComm · .mul52hi 52)
  | .mul32u => (mkComm · .mul32u 32)
  | .mul32s => (mkComm · .mul32s 32)
  | .adc => mkAdc
  | .sbb => mkSbb
  | .carry w => (mkFlag · (.carry w))
  | .borrow w => (mkFlag · (.borrow w))
  | .ovfAdd w => (mkFlag · (.ovfAdd w))
  | .ovfSub w => (mkFlag · (.ovfSub w))
  | .eqz => mkEqz
  | .and => mkAnd
  | .or => mkOr
  | .xor => mkXor
  | .shr => mkShr
  | .shl => mkShl
  | .ext lo len => (mkExt · lo len)
  | .mux => mkMux
  | .ltu => mkLtu
  | o => (mkGen · o)

/-- Apply an operation.  The result is `poison` where nothing can be said. -/
def mkOp (k : Aligns) (o : Op) (x y z : SV) (b : Bld) : SV × Bld := route o k x y z b

theorem mkOp_eq (k : Aligns) (o : Op) (x y z : SV) (b : Bld) : mkOp k o x y z b =
  match o with
  | .add => mkAdd k x y z b
  | .sub => mkSub k x y z b
  | .mul | .umulh | .smulh => mkComm k o 64 x y z b
  | .mul52lo | .mul52hi => mkComm k o 52 x y z b
  | .mul32u | .mul32s => mkComm k o 32 x y z b
  | .adc => mkAdc k x y z b
  | .sbb => mkSbb k x y z b
  | .carry _ | .borrow _ | .ovfAdd _ | .ovfSub _ => mkFlag k o x y z b
  | .eqz => mkEqz k x y z b
  | .and => mkAnd k x y z b
  | .or => mkOr k x y z b
  | .xor => mkXor k x y z b
  | .shr => mkShr k x y z b
  | .shl => mkShl k x y z b
  | .ext lo len => mkExt k lo len x y z b
  | .mux => mkMux k x y z b
  | .ltu => mkLtu k x y z b
  | _ => mkGen k o x y z b := by
  cases o <;> rfl

/-- `alts[idx]`, 0 if out of range. -/
def mkSel (idx : SV) (alts : List SV) (b : Bld) : SV × Bld :=
  match idx with
  | .c v => (alts.getD v.toNat (.c 0), b)
  | _ =>
    match toAtom idx b with
    | none => (.poison, b)
    | some (i, b) =>
      match toAtoms alts b with
      | none => (.poison, b)
      | some (l, b) => let r := b.node (.sel i l); (.n r.1, r.2)

end Isa.Sym
