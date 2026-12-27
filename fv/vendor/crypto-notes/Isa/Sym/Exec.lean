import Isa.Sym.App
import Isa.Sym.Taint
import Isa.WellFormed
/-!
# The symbolic executor

`check` runs a program symbolically from the entry of a job and returns a contract and the word
function that the code computes.  `Sym/Sound.lean` proves that the contract is then valid.
-/
namespace Isa.Sym
open Core X86

/-- A contract that may be applied when its entry is reached: function number `f`, of the first
`nArg` inputs, with `nOut` results. -/
structure Use where
  f : Nat
  c : Contract
  nArg : Nat
  nOut : Nat
  deriving DecidableEq, Repr, Inhabited

structure Job where
  entry : Nat
  regions : List Region
  aligns : List (Nat × Nat × Nat)
  pre : List (Place × Val)      -- inputs below `nArg` may be computed with, the others only moved
  nArg : Nat
  pub : List Nat
  outs : List Place             -- the results, in order
  steps : Nat                   -- instructions and applied contracts
  uses : List Use
  path : List Bool := []        -- outcomes of the branches on public data, in order (true: taken)
  dead : Nat := 0               -- bit 4i + k: flag k as set by instruction i is not read (it is left unknown)
  entries : Nat := 0            -- the number of entries of tables that are read at a public index (0: by the width of the index)
  stride : Nat := 0             -- their distance in bytes (0: by the way the index was computed)
  once : Bool := false          -- no byte outside the stack and the data blocks is accessed twice
  want : Option (List Nat) := none   -- the nodes that are worth remembering (see `Bld`)
  deriving DecidableEq, Repr, Inhabited

structure St where
  regs : Trie SV
  mem : SMem
  rip : SV
  B : Bld
  leaks : List Atom
  path : List Bool

/-- What stays fixed during a run. -/
structure Cfg where
  p : Program
  c : Contract        -- regions and alignments of the job
  nData : Nat
  code : Trie Instr
  rs : List Region
  al : Aligns
  uses : Trie (List Use)
  dead : Nat
  entries : Nat
  stride : Nat
  idx : Trie (List Region)   -- the regions by base and block of 256 bytes

def getReg (regs : Trie SV) (l : Loc) : SV := (regs.get l).getD .poison

def srcVal (regs : Trie SV) (ld : List SV) : Src → SV
  | .loc l => getReg regs l
  | .m i => ld.getD i (.c 0)
  | .c v => .c v

/-- Syntactic equality of expressions. -/
def sameE : E → E → Bool
  | .src a, .src b => decide (a = b)
  | .op o a b c, .op o' a' b' c' => decide (o = o') && sameE a a' && sameE b b' && sameE c c'
  | _, _ => false

/-- Operations whose value on two equal first arguments is their value on zeros. -/
def cancels : Op → Bool
  | .xor | .sub | .sbb | .borrow _ | .ovfSub _ | .ltu | .lts => true
  | _ => false

/-- The offset lies below the end of a region of the base, so that the address does not wrap around. -/
def inside (rs : List Region) (b : Nat) (off : W) : Bool := rs.any fun r => Nat.beq r.base b && Nat.blt off.toNat r.hi

/-- Tests and comparisons of pointers that the regions decide. -/
def ptrOp (rs : List Region) (b : Nat) (x : W) : Op → SV → SV → Option SV
  | .eqz, _, _ => if x ≠ 0 ∧ inside rs b x = true then some (.c 0) else none
  | .and, .p b' y, _ => if b' = b ∧ y = x then some (.p b x) else none
  | .or, .p b' y, _ => if b' = b ∧ y = x then some (.p b x) else none
  | .borrow 64, .p b' y, .c z =>
    if b' = b ∧ z = 0 ∧ inside rs b x = true ∧ inside rs b y = true then some (.c (W.ofBool (x.toNat < y.toNat))) else none
  | _, _, _ => none

def mkOpG (g : Cfg) (o : Op) (x y z : SV) (B : Bld) : SV × Bld :=
  match x with
  | .p b off =>
    match ptrOp g.rs b off o y z with
    | some r => (r, B)
    | none => mkOp g.al o x y z B
  | _ => mkOp g.al o x y z B

/-- A test of low bits of a register against a constant does not need the truncation. -/
def andExt : Op → E → E → Option (Src × W)
  | .and, .op (.ext 0 w) (.src s) _ _, .src (.c v) => if v.toNat < 2 ^ w then some (s, v) else none
  | _, _, _ => none

def evalE (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) : E → Bld → SV × Bld
  | .src s, B => (srcVal regs ld s, B)
  | .sym (.code j), B => (.code j, B)
  | .sym (.data j), B => (if j < g.nData then .p j 0 else .poison, B)
  | .next, B => (.code (i + 1), B)
  | .op o a b c, B =>
    match andExt o a b with
    | some (s, v) => mkOpG g .and (srcVal regs ld s) (.c v) (.c 0) B
    | none =>
    if cancels o && sameE a b then
      let rc := evalE g i regs ld c B
      mkOp g.al o (.c 0) (.c 0) rc.1 rc.2
    else
      match evalE g i regs ld a B with
      | (va, B) =>
        match o, va with
        | .mux, .c v => if v = 0 then evalE g i regs ld c B else evalE g i regs ld b B
        | _, _ =>
          match evalE g i regs ld b B with
          | (vb, B) =>
            match evalE g i regs ld c B with
            | (vc, B) => mkOpG g o va vb vc B
  | .sel x alts, B =>
    match evalE g i regs ld x B with
    | (vx, B) => mkSel vx (alts.map (srcVal regs ld)) B

/-- Evaluation; a delayed operation is added to the program. -/
def evalF (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) (e : E) (B : Bld) : SV × Bld :=
  match evalE g i regs ld e B with
  | (v, B) => force v B

def evalList (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) : List E → Bld → List SV × Bld
  | [], B => ([], B)
  | e :: r, B =>
    match evalF g i regs ld e B with
    | (v, B) =>
      match evalList g i regs ld r B with
      | (vs, B) => (v :: vs, B)

def isFlag (l : Loc) : Bool := 16 ≤ l && l < 20

def evalFlag (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) (l : Loc) (e : E) (B : Bld) : SV × Bld :=
  if g.dead.testBit (4 * i + (l - 16)) then (.poison, B) else evalE g i regs ld e B

/-- The assignments of an instruction, into `out`; flags stay unevaluated until they are read. -/
def evalSets (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) :
    List (Loc × E) → Trie SV → Bld → Option (Trie SV × Bld)
  | [], out, B => some (out, B)
  | (l, e) :: r, out, B =>
    if l < Loc.count then
      match (if isFlag l then evalFlag g i regs ld l e B else evalF g i regs ld e B) with
      | (v, B) => evalSets g i regs ld r (out.set l v) B
    else none

def setUndef : List Loc → Trie SV → Option (Trie SV)
  | [], out => some out
  | l :: r, out => if l < Loc.count then setUndef r (out.set l .poison) else none

/-- Records that the values may be observed. -/
def addLeaks : List SV → List Atom → Bld → Option (List Atom × Bld)
  | [], lk, B => some (lk, B)
  | .c _ :: r, lk, B => addLeaks r lk B
  | .p _ _ :: r, lk, B => addLeaks r lk B
  | .code _ :: r, lk, B => addLeaks r lk B
  | .cp _ _ :: r, lk, B => addLeaks r lk B
  | v :: r, lk, B =>
    match toAtom v B with
    | none => none
    | some (a, B) => addLeaks r (a :: lk) B

/-- Assumes that the values are not zero. -/
def addAsserts : List SV → Bld → Option Bld
  | [], B => some B
  | v :: r, B =>
    match toAtom v B with
    | none => none
    | some (.c x, B) => if x = 0 then none else addAsserts r B
    | some (a, B) => addAsserts r (B.push (.assert a))

def idxKey (b blk : Nat) : Nat := b % 64 + 64 * (blk + b / 64)

def idxAdd (r : Region) : Nat → Nat → Trie (List Region) → Trie (List Region)
  | 0, _, t => t
  | n + 1, blk, t => idxAdd r n (blk + 1) (t.set (idxKey r.base blk) (r :: (t.get (idxKey r.base blk)).getD []))

/-- A table of the regions; those of data blocks are entered once. -/
def index (nData : Nat) : List Region → Trie (List Region)
  | [] => Trie.empty
  | r :: l =>
    if r.base < nData then idxAdd r 1 0 (index nData l)
    else idxAdd r (min 4096 ((r.hi + 255) / 256 - r.lo / 256)) (r.lo / 256) (index nData l)

def accFast (g : Cfg) (b o size : Nat) (st : Bool) : Bool :=
  match g.idx.get (idxKey b (if b < g.nData then 0 else o / 256)) with
  | some l => accOk l b o size st || accOk g.rs b o size st
  | none => accOk g.rs b o size st

/-- The address of an access: a pointer into a region (any pointer, for a prefetch). -/
def evalAddr (g : Cfg) (i : Nat) (regs : Trie SV) (x : Access) (B : Bld) : Option (Nat × W × Bld) :=
  match evalE g i regs [] x.addr B with
  | (.p b off, B) =>
    if alignOk g.al b off x.align &&
        (x.size == 0 && x.store.isEmpty && !x.load || accFast g b off.toNat x.size (!x.store.isEmpty)) then
      some (b, off, B)
    else none
  | _ => none

def doLoad (m : SMem) (x : Access) (b : Nat) (off : W) (B : Bld) : Option (List SV × Bld) :=
  if x.load then m.load b off.toNat x.size B else some ([], B)

def doStore (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) (m : SMem) (x : Access) (b : Nat) (off : W) (B : Bld) :
    Option (SMem × Bld) :=
  if x.store.isEmpty then some (m, B) else
    match evalList g i regs ld x.store B with
    | (ws, B) => SMem.store g.rs m b off.toNat x.size ws B

/-- An address that is a pointer plus a word. -/
def splitAddr (g : Cfg) (i : Nat) (regs : Trie SV) (B : Bld) : E → Option (Nat × W × Atom × Bld)
  | .op .add x y _ =>
    match evalE g i regs [] x B with
    | (vx, B) =>
      match evalE g i regs [] y B with
      | (vy, B) =>
        match vx, vy with
        | .p b off, v => (toAtom v B).map fun r => (b, off, r.1, r.2)
        | v, .p b off => (toAtom v B).map fun r => (b, off, r.1, r.2)
        | _, _ => none
  | _ => none

def defOf (B : Bld) : Atom → Option Stmt
  | .n k => B.rev.lookup k
  | _ => none

def slicesOf (B : Bld) (a : Atom) : List Slice :=
  match defOf B a with
  | some (.cat l) => l
  | _ => [⟨a, 0, 64⟩]

/-- A guess `(q, s, k)` with `a = q * s + k`. -/
def guessIndex (B : Bld) : Nat → Atom → List Slice × W × W
  | 0, a => (slicesOf B a, 1, 0)
  | f + 1, a =>
    match defOf B a with
    | some (.op .add x (.c k) _) => let r := guessIndex B f x; (r.1, r.2.1, r.2.2 + k)
    | some (.op .mul x (.c s) _) | some (.op .mul52lo x (.c s) _) | some (.op .mul32u x (.c s) _) =>
      let r := guessIndex B f x; (r.1, r.2.1 * s, r.2.2 * s)
    | some (.cat (⟨.c 0, _, n⟩ :: l)) => (l, 1 <<< n, 0)
    | _ => (slicesOf B a, 1, 0)

/-- The inverse of an odd word. -/
def inverse (x : W) : W := (List.range 6).foldl (fun y _ => y * (2 - x * y)) 1

/-- The same, by exact division if the stride is given. -/
def findIndex (g : Cfg) (a : Atom) (B : Bld) : (List Slice × W × W) × Bld :=
  if g.stride = 0 then (guessIndex B 4 a, B) else
    let e := tzAux 64 g.stride
    let t := mkOp [] .shr (.ofAtom a) (.c (BitVec.ofNat 64 e)) (.c 0) B
    let q := mkOp [] .mul t.1 (.c (inverse (BitVec.ofNat 64 (g.stride >>> e)))) (.c 0) t.2
    match toAtom q.1 q.2 with
    | some r => (([⟨r.1, 0, 64⟩], BitVec.ofNat 64 g.stride, 0), r.2)
    | none => (([], 0, 0), B)

def loadRows (m : SMem) (b size s : Nat) : Nat → Nat → Bld → Option (List (List SV) × Bld)
  | 0, _, B => some ([], B)
  | n + 1, o, B =>
    match m.load b o size B with
    | none => none
    | some (ws, B) =>
      match loadRows m b size s n (o + s) B with
      | none => none
      | some (rows, B) => some (ws :: rows, B)

def selWords (q : SV) (rows : List (List SV)) : Nat → Nat → Bld → List SV × Bld
  | 0, _, B => ([], B)
  | n + 1, j, B =>
    match mkSel q (rows.map (·.getD j (.c 0))) B with
    | (v, B) =>
      match selWords q rows n (j + 1) B with
      | (vs, B) => (v :: vs, B)

/-- A load from one of the `n` entries of a table: the index `a` is assumed to be `q * s + k` with `q < n`. -/
def loadEntry (g : Cfg) (m : SMem) (x : Access) (b : Nat) (off : W) (a : Atom) (q : List Slice) (s k : W) (n : Nat)
    (B : Bld) : Option (List SV × Bld) :=
  if x.load && x.store.isEmpty && Nat.blt 0 n && Nat.blt n (2 ^ 32) && Nat.beq (s.toNat % x.align) 0 &&
      alignOk g.al b (off + k) x.align && Nat.blt 0 x.size &&
      accFast g b (off + k).toNat (s.toNat * (n - 1) + x.size) false then
    match mkOp [] .mul (.cat q) (.c s) (.c 0) B with
    | (t, B) =>
      match mkOp [] .add t (.c k) (.c 0) B with
      | (t, B) =>
        match mkOp [] .xor (.ofAtom a) t (.c 0) B with
        | (t, B) =>
          match mkOp [] .eqz t (.c 0) (.c 0) B with
          | (same, B) =>
            match mkOp [] .ltu (.cat q) (.c (BitVec.ofNat 64 n)) (.c 0) B with
            | (less, B) =>
              match addAsserts [same, less] B with
              | none => none
              | some B =>
                match loadRows m b x.size s.toNat n (off + k).toNat B with
                | none => none
                | some (rows, B) => some (selWords (.cat q) rows ((x.size + 7) / 8) 0 B)
  else none

def entriesOf (g : Cfg) (q : List Slice) : Nat :=
  if g.entries = 0 then 2 ^ min 16 (q.map (·.len)).sum else g.entries

def doIndexed (g : Cfg) (i : Nat) (regs : Trie SV) (m : SMem) (B : Bld) (x : Access) : Option (List SV × Atom × Bld) :=
  match splitAddr g i regs B x.addr with
  | none => none
  | some (b, off, a, B) =>
    match findIndex g a B with
    | ((q, s, k), B) =>
      match loadEntry g m x b off a q s k (entriesOf g q) B with
      | none => none
      | some (ld, B) => some (ld, a, B)

/-- The memory access of an instruction: the loaded words and the memory after the store.  An index that is
not constant counts as observed. -/
def doAccess (g : Cfg) (i : Nat) (regs : Trie SV) (m : SMem) (lk : List Atom) (B : Bld) :
    Option Access → Option (List SV × SMem × List Atom × Bld)
  | none => some ([], m, lk, B)
  | some x =>
    match evalAddr g i regs x B with
    | none =>
      match doIndexed g i regs m B x with
      | none => none
      | some (ld, a, B) => some (ld, m, a :: lk, B)
    | some (b, off, B) =>
      match doLoad m x b off B with
      | none => none
      | some (ld, B) =>
        match doStore g i regs ld m x b off B with
        | none => none
        | some (m, B) => some (ld, m, lk, B)

/-- The next instruction.  A branch on a value that is not constant follows the job's path: the
condition is assumed and counts as observed. -/
def doNext (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) (lk : List Atom) (path : List Bool) (B : Bld) :
    Next → Option (SV × List Atom × List Bool × Bld)
  | .fall => some (.code (i + 1), lk, path, B)
  | .jump t =>
    match evalE g i regs ld t B with
    | (v, B) => some (v, lk, path, B)
  | .branch c t =>
    match evalE g i regs ld c B with
    | (.c v, B) =>
      if v = 0 then some (.code (i + 1), lk, path, B) else
        match evalE g i regs ld t B with
        | (v, B) => some (v, lk, path, B)
    | (vc, B) =>
      match toAtom vc B, path with
      | some (a, B), true :: path =>
        match evalE g i regs ld t (B.push (.assert a)) with
        | (v, B) => some (v, a :: lk, path, B)
      | some (a, B), false :: path =>
        some (.code (i + 1), a :: lk, path, (B.push (.op .eqz a (.c 0) (.c 0))).push (.assert (.n B.next)))
      | _, _ => none

/-- The observed operands; a prefetch may have a pointer plus a word as its address. -/
def doLeaks (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) (μ : Micro) (lk : List Atom) (B : Bld) :
    Option (List Atom × Bld) :=
  match addLeaks (evalList g i regs ld μ.leaks B).1 lk (evalList g i regs ld μ.leaks B).2 with
  | some r => some r
  | none =>
    match μ.acc, μ.leaks with
    | none, [e] => (splitAddr g i regs B e).map fun r => (r.2.2.1 :: lk, r.2.2.2)
    | _, _ => none

def stepMicro (g : Cfg) (i : Nat) (μ : Micro) (S : St) : Option St :=
  match doAccess g i S.regs S.mem S.leaks S.B μ.acc with
  | none => none
  | some (ld, m, lk, B) =>
    match evalSets g i S.regs ld μ.sets S.regs B with
    | none => none
    | some (out, B) =>
      match setUndef μ.undef out with
      | none => none
      | some out =>
          match doLeaks g i S.regs ld μ lk B with
          | none => none
          | some (lk, B) =>
            match evalList g i S.regs ld μ.require B with
            | (rq, B) =>
              match addAsserts rq B with
              | none => none
              | some B =>
                match doNext g i S.regs ld lk S.path B μ.next with
                | none => none
                | some (rip, lk, path, B) => some ⟨out, m, rip, B, lk, path⟩

/-! ## Applying a contract -/

/-- While a contract is applied, base `codeBase + i` stands for the address of instruction `i`, so that
addresses of code can be handed over as pointers (for prefetching). -/
def codeBase : Nat := 4294967296

def asPtr : SV → SV
  | .code i => .p (codeBase + i) 0
  | .cp i off => .p (codeBase + i) off
  | v => v

def unPtr : SV → SV
  | .p b off => if b < codeBase then .p b off else if off = 0 then .code (b - codeBase) else .cp (b - codeBase) off
  | v => v

def peek (S : St) (nData : Nat) (μ : BaseMap) : Place → Option SV
  | .reg l => S.regs.get l
  | .cell b k =>
    match μ.get nData b with
    | some (b', d) => if d % 8 = 0 then S.mem.getCell b' (d / 8 + k) else none
    | none => none

/-- Finds where the bases of a contract lie (a guess; it is checked by `matchPre` and `layoutOk`). -/
def guessBases (S : St) (nData : Nat) : List (Place × Val) → BaseMap → BaseMap
  | [], μ => μ
  | (pl, .ptr b off) :: r, μ =>
    match μ.get nData b, (peek S nData μ pl).map asPtr with
    | none, some (.p b' off') => guessBases S nData r ((b, b', (off' - off).toNat) :: μ)
    | _, _ => guessBases S nData r μ
  | _ :: r, μ => guessBases S nData r μ

def fetch (g : Cfg) (c : Contract) (μ : BaseMap) (regs : Trie SV) (m : SMem) (B : Bld) : Place → Option (SV × Bld)
  | .reg l => some (getReg regs l, B)
  | .cell b k => fetchCell g.p c μ m b k B

def mapPtr (nData : Nat) (μ : BaseMap) (b : Nat) (off : W) : Option SV :=
  match μ.get nData b with
  | some (b', d) => some (.p b' (BitVec.ofNat 64 d + off))
  | none => none

/-- Checks the precondition of a contract and collects its inputs. -/
def matchPre (g : Cfg) (c : Contract) (μ : BaseMap) (regs : Trie SV) (m : SMem) :
    List (Place × Val) → Trie SV → Bld → Option (Trie SV × Bld)
  | [], a, B => some (a, B)
  | (pl, v) :: r, a, B =>
    match fetch g c μ regs m B pl with
    | none => none
    | some (w, B) =>
      match v with
      | .inp i =>
        if (a.get i).isNone then matchPre g c μ regs m r (a.set i (force w B).1) (force w B).2
        else if a.get i = some (force w B).1 ∧ (force w B).1 ≠ .poison then matchPre g c μ regs m r a (force w B).2      -- an input at a second place
        else none
      | .c x => if w = .c x then matchPre g c μ regs m r a B else none
      | .code j => if w = .code j then matchPre g c μ regs m r a B else none
      | .ptr b off => if mapPtr g.nData μ b off = some (asPtr w) then matchPre g c μ regs m r a B else none
      | .any => matchPre g c μ regs m r a B
      | .out _ | .low _ _ => none

/-- The inputs `i .. i+n-1` as atoms. -/
def argAtoms (a : Trie SV) : Nat → Nat → Bld → Option (List Atom × Bld)
  | 0, _, B => some ([], B)
  | n + 1, i, B =>
    match a.get i with
    | none => none
    | some v =>
      match toAtom v B with
      | none => none
      | some (x, B) =>
        match argAtoms a n (i + 1) B with
        | none => none
        | some (xs, B) => some (x :: xs, B)

def postVal (nData : Nat) (μ : BaseMap) (a : Trie SV) (base nOut : Nat) : Val → SV
  | .c v => .c v
  | .ptr b off => unPtr ((mapPtr nData μ b off).getD .poison)
  | .code j => .code j
  | .inp i => (a.get i).getD .poison
  | .out j => if j < nOut then .n (base + j) else .poison
  | .any | .low _ _ => .poison

def postRegs (f : Val → SV) : List (Place × Val) → Trie SV → Option (Trie SV)
  | [], regs => some regs
  | (.reg l, v) :: r, regs => if l < Loc.count then postRegs f r (regs.set l (f v)) else none
  | _ :: r, regs => postRegs f r regs

def postCells (f : Val → SV) : List (Place × Val) → List (Nat × Nat × SV)
  | [] => []
  | (.cell b k, v) :: r => (b, k, f v) :: postCells f r
  | _ :: r => postCells f r

def basesOf (g : Cfg) (u : Use) (S : St) : BaseMap := guessBases S g.nData u.c.pre (guessBases S g.nData u.c.pre [])

def stepUseAt (g : Cfg) (u : Use) (μ : BaseMap) (S : St) : Option St :=
    match matchPre g u.c μ S.regs S.mem u.c.pre Trie.empty S.B with
    | none => none
    | some (a, B) =>
      match argAtoms a u.nArg 0 B with
      | none => none
      | some (args, B) =>
        match addLeaks (u.c.pub.map fun i => (a.get i).getD .poison) S.leaks B with
        | none => none
        | some (lk, B) =>
          let f := postVal g.nData μ a B.next u.nOut
          match postRegs f u.c.post S.regs with
          | none => none
          | some regs =>
            match putCells g.p g.rs u.c μ S.mem (postCells f u.c.post) (B.push (.app u.f args u.nOut)) with
            | none => none
            | some (m, B) => some ⟨regs, m, f u.c.exit, B, lk, S.path⟩

def stepUse (g : Cfg) (u : Use) (S : St) : Option St :=
  if layoutOk g.p g.c u.c (basesOf g u S) then stepUseAt g u (basesOf g u S) S else none

/-- The constants and pointers that the contract wants are in place. -/
def constsMatch (S : St) (nData : Nat) (μ : BaseMap) : List (Place × Val) → Bool
  | [] => true
  | (pl, .c v) :: r => decide (peek S nData μ pl = some (.c v)) && constsMatch S nData μ r
  | (pl, .code j) :: r => decide (peek S nData μ pl = some (.code j)) && constsMatch S nData μ r
  | (pl, .ptr b off) :: r => decide ((peek S nData μ pl).map asPtr = mapPtr nData μ b off) && constsMatch S nData μ r
  | _ :: r => constsMatch S nData μ r

def fits (g : Cfg) (S : St) (u : Use) (μ : BaseMap) : Bool :=
  constsMatch S g.nData μ u.c.pre && layoutOk g.p g.c u.c μ

/-- The first of the contracts whose constants, pointers and regions fit. -/
def pickUse (g : Cfg) (S : St) : List Use → Option Use
  | [] => none
  | u :: r =>
    if fits g S u (guessBases S g.nData u.c.pre (guessBases S g.nData u.c.pre [])) then some u else pickUse g S r

def findUse (g : Cfg) (S : St) (i : Nat) : Option Use :=
  match g.uses.get i with
  | some l => pickUse g S l
  | none => none

def stepS (g : Cfg) (S : St) : Option St :=
  match S.rip with
  | .code i =>
    match findUse g S i with
    | some u => if u.c.entry = i then stepUse g u S else none
    | none =>
      match g.code.get i with
      | none => none
      | some ins =>
        match sem ins with
        | none => none
        | some μ => stepMicro g i μ S
  | _ => none

def runS (g : Cfg) : Nat → St → Option St
  | 0, S => some S
  | n + 1, S =>
    match stepS g S with
    | none => none
    | some S' => runS g n S'

/-! ## Discipline of the stack

The model has no signals and no shadow stack.  These refusals keep accepted code fit for both: nothing is kept
more than 128 bytes below `rsp`, and a return goes to the instruction after the matching call.  (A load of bytes that have been below
that line gives an unknown value; so do the bytes below it at the start.  Other bytes that were never stored to may be
moved, or be part of an argument of a contract: they are inputs of the job, of which nothing is known.)
A job may also ask that no byte of a buffer is read or written twice, or handed to a contract that takes an input from it;
a contract that only writes it counts as one access. -/

structure Guard where
  top : Nat                   -- the highest that the line `rsp - 128` has been
  fresh : Nat                 -- bit o: byte o, below `top`, has been stored to and has stayed above the line
  stale : Nat                 -- bit o: byte o has come below the line since it was stored to
  once : Bool                 -- the job asks that no byte of a buffer is accessed twice
  used : Nat                  -- the bytes of the buffers that have been accessed
  calls : List (Nat × Nat)    -- open calls: place of the return address, instruction to return to
  done : Bool                 -- the return to the caller of the job has happened
  deriving Inhabited

def biased (sp : W) : Nat := (sp.toNat + 0x10000000000) % 2 ^ 64
def lineOf (sp : W) : Nat := biased sp - (0x10000000000 + 128)

def Guard.valid (G : Guard) (o size : Nat) : Bool :=
  Nat.ble G.top o || Nat.beq ((G.fresh >>> o) % 2 ^ (min size (G.top - o))) (2 ^ (min size (G.top - o)) - 1)

def Guard.mark (G : Guard) (o size : Nat) : Guard :=
  if o < G.top then
    { G with fresh := G.fresh ||| ((2 ^ size - 1) <<< o), stale := G.stale ^^^ (G.stale &&& ((2 ^ size - 1) <<< o)) }
  else G

def Guard.raise (G : Guard) (l : Nat) : Guard :=
  { G with fresh := (G.fresh >>> l) <<< l, top := max G.top l,
           stale := G.stale ||| G.fresh % 2 ^ l ||| ((2 ^ (l - G.top) - 1) <<< G.top) }

/-- Words that are only moved may be read where nothing has been stored, unless they have come below the line since. -/
def Guard.readable (G : Guard) (m : SMem) (b o size : Nat) : Bool :=
  G.valid o size || (List.range ((o + size + 7) / 8 - o / 8)).all fun i =>
    match m.raw b (o / 8 + i) with
    | some ((.poison, _), _) => true
    | some ((v, unknown), _) => (v matches .pass _) && Nat.beq ((G.stale >>> (8 * (o / 8 + i))) % 256) 0 || [0, 1, 2, 3, 4, 5, 6, 7].all fun j => G.valid (8 * (o / 8 + i) + j) 1 || unknown.contains j
    | none => false

def unwritten (m : SMem) (b o : Nat) : Bool :=
  Nat.beq (o % 8) 0 && match m.raw b (o / 8) with
    | some (_, w) => !w
    | none => false

/-- A return, or a contract that ends with one; `ok` says that it may leave the job. -/
def Guard.ret (G : Guard) (sp' : W) (rip : SV) (ok : Bool) : Option Guard :=
  match G.calls with
  | (slot, j) :: r => if slot + 8 = biased sp' ∧ rip = .code j then some { G with calls := r } else none
  | [] => if ok then some { G with done := true } else none

def Guard.keeps (G : Guard) (sp' : W) : Bool :=
  match G.calls with
  | (slot, _) :: _ => Nat.ble (biased sp') slot
  | [] => true

def guardAt (S : St) (sp : W) (G : Guard) (x : Access) (b o : Nat) : Option Guard :=
  if Nat.ble G.top o then some G
  else if Nat.ble (lineOf sp) o && (!x.load || G.readable S.mem b o x.size) then
    some (if x.store.isEmpty then G else G.mark o x.size)
  else none

/-- An access to a buffer. -/
def Guard.use (G : Guard) (g : Cfg) (b o size : Nat) : Option Guard :=
  if G.once && Nat.ble g.nData b then
    if Nat.beq (G.used &&& (2 ^ size - 1) <<< (65536 * (b - g.nData) + o)) 0 then
      some { G with used := G.used ||| (2 ^ size - 1) <<< (65536 * (b - g.nData) + o) }
    else none
  else some G

def guardAccess (g : Cfg) (i : Nat) (S : St) (b : Nat) (sp : W) (G : Guard) : Option Access → Option Guard
  | none => some G
  | some x =>
    match (evalE g i S.regs [] x.addr S.B).1 with
    | .p c o => if Nat.beq c b then guardAt S sp G x b o.toNat else G.use g c o.toNat x.size
    | _ =>
      match splitAddr g i S.regs S.B x.addr with
      | some r => if r.1 = b ∨ (G.once = true ∧ g.nData ≤ r.1) then none else some G
      | none => none

/-- An instruction that moves the stack pointer. -/
def guardMove (i : Nat) (S S' : St) (b : Nat) (sp sp' : W) (G : Guard) (m : Mn) : Option Guard :=
  match
    (match m with
    | .s .call => some { G with calls := (biased sp', i + 1) :: G.calls }
    | .s .ret => G.ret sp' S'.rip (unwritten S.mem b sp.toNat)
    | .micro _ => none
    | _ => if G.keeps sp' then some G else none : Option Guard) with
  | some G => some (if lineOf sp < lineOf sp' then G.raise (lineOf sp') else G)
  | none => none

def guardInstr (g : Cfg) (i : Nat) (S S' : St) (b : Nat) (sp sp' : W) (G : Guard) (m : Mn) (μ : Micro) : Option Guard :=
  match guardAccess g i S b sp G μ.acc with
  | none => none
  | some G => if Nat.beq sp.toNat sp'.toNat then some G else guardMove i S S' b sp sp' G m

def onStack (nData : Nat) (μ : BaseMap) (b : Nat) : Place → Option Nat
  | .cell c k =>
    match μ.get nData c with
    | some (c', d) => if c' = b then some (d + 8 * k) else none
    | none => none
  | _ => none

def markPost (nData : Nat) (μ : BaseMap) (b : Nat) (pre : List (Place × Val)) : List (Place × Val) → Guard → Guard
  | [], G => G
  | e :: r, G =>
    match onStack nData μ b e.1 with
    | some o => markPost nData μ b pre r (if !Nat.beq ((G.stale >>> o) % 256) 0 && pre.contains e then G else G.mark o 8)
    | none => markPost nData μ b pre r G

/-- The contract leaves input `k` where it is, or forgets it. -/
def idle (c : Contract) (pl : Place) (k : Nat) : Bool :=
  c.exit != .inp k && c.post.all fun e => match e.2 with
    | .inp j => !Nat.beq j k || e.1 == pl
    | .low j _ => !Nat.beq j k
    | _ => true

def insertCall (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: r => if x.1 < y.1 then x :: y :: r else y :: insertCall x r

/-- The words of base `c` (which lies at offset `d`) that hold the address of an instruction and lie above `sp`:
a segment that begins or ends inside a call has the return address among them. -/
def openCalls (c d : Nat) (sp : W) : List (Place × Val) → List (Nat × Nat)
  | [] => []
  | (.cell b k, .code j) :: r =>
    if b = c ∧ biased sp ≤ 0x10000000000 + d + 8 * k then insertCall (0x10000000000 + d + 8 * k, j) (openCalls c d sp r)
    else openCalls c d sp r
  | _ :: r => openCalls c d sp r

def openAfter (c d : Nat) (sp : W) (k : Contract) : List (Nat × Nat) :=
  openCalls c d sp (k.post ++ k.pre.filter fun e => match e.2 with
    | .code _ => (k.post.lookup e.1).isNone
    | _ => false)

def writesOnly (c : Contract) (r : Region) : Bool :=
  r.w && c.pre.all fun e => match e.1 with
    | .cell d _ => !Nat.beq d r.base
    | _ => true

/-- The buffers that are given to a contract count as accessed. -/
def handOver (g : Cfg) (b : Nat) (own : Option Nat) (μ : BaseMap) : List Region → Guard → Option Guard
  | [], G => some G
  | r :: l, G => match μ.region g.nData r with
    | some x => (if own = some r.base ∨ x.base = b then some G else G.use g x.base x.lo (x.hi - x.lo)).bind (handOver g b own μ l)
    | none => if own = some r.base then handOver g b own μ l G else none

def guardUse (g : Cfg) (S S' : St) (b : Nat) (sp sp' : W) (G : Guard) (u : Use) (μ : BaseMap) : Option Guard :=
  let own := match u.c.pre.lookup (.reg 4) with
    | some (.ptr c _) => some c
    | _ => none
  if u.c.regions.all (fun r => decide (own = some r.base) || match μ.region g.nData r with
        | some x => (!Nat.beq x.base b || Nat.ble (lineOf sp) x.lo) &&
            (!G.once || Nat.beq x.base b || Nat.blt x.base g.nData || writesOnly u.c r)
        | none => false) &&
      u.c.pre.all (fun e => match onStack g.nData μ b e.1, e.2 with
        | none, _ => true
        | some o, .inp k => Nat.beq ((G.stale >>> o) % 256) 0 || (Nat.ble u.nArg k && idle u.c e.1 k)
        | some o, _ => G.valid o 8) then
    (handOver g b own μ u.c.regions G).bind fun G =>
    let G := (markPost g.nData μ b u.c.pre u.c.post G).raise (lineOf sp')
    let at_ := (own.bind fun c => (μ.get g.nData c).map fun x => (c, x.2)).getD (0, 0)
    let before := openCalls at_.1 at_.2 sp u.c.pre
    if G.calls.take before.length = before then
      let G := { G with calls := G.calls.drop before.length }
      match u.c.exit, u.c.pre.find? (fun e => decide (e.2 = u.c.exit)) with
      | .inp _, some e => G.ret sp' S'.rip (match onStack g.nData μ b e.1 with
          | some o => unwritten S.mem b o
          | none => false)
      | .code _, _ => if G.keeps sp' then some { G with calls := openAfter at_.1 at_.2 sp' u.c ++ G.calls } else none
      | _, _ => none
    else none
  else none

def guardWith (S S' : St) (G : Guard) (f : Nat → W → W → Option Guard) : Option (St × Guard) :=
  match S.regs.get 4, S'.regs.get 4 with
  | none, none => some (S', G)
  | some (.p b sp), some (.p b' sp') =>
    if Nat.beq b b' && !G.done then
      match f b sp sp' with
      | some G' => some (S', G')
      | none => none
    else none
  | _, _ => none

/-- At the start every byte below the line counts as having been below it: what a part of a function left there before a
cut could have been overwritten by a signal since. -/
def Guard.init (j : Job) (S : St) : Guard :=
  match S.regs.get 4 with
  | some (.p b sp) => ⟨lineOf sp, 0, 2 ^ lineOf sp - 1, j.once, 0, openCalls b 0 sp j.pre, false⟩
  | _ => ⟨0, 0, 0, j.once, 0, [], false⟩

/-- Words above the line of which the contract keeps silent: those that have been below it, and old return addresses. -/
def Guard.hide (G : Guard) (S : St) : Place → SV → Bool
  | .cell b' k, v =>
    match S.regs.get 4 with
    | some (.p b sp) => Nat.beq b b' && Nat.ble (lineOf sp) (8 * k) &&
        (!Nat.beq ((G.stale >>> (8 * k)) % 256) 0 || match v with
          | .code j => Nat.ble (biased sp) (0x10000000000 + 8 * k) && !G.calls.contains (0x10000000000 + 8 * k, j)
          | _ => false)
    | _ => false
  | _, _ => false

/-- The open calls are those that the contract shows, and what the contract says of the stack above the line has stayed above it. -/
def Guard.final (G : Guard) (S : St) (c : Contract) : Bool :=
  match S.regs.get 4 with
  | some (.p b sp) =>
    decide (G.calls = openAfter b 0 sp c) && (!G.done || G.calls.isEmpty) &&
    (Nat.ble G.top (lineOf sp) || c.post.all fun
      | (_, .any) => true
      | (.cell b' k, _) => !Nat.beq b b' || Nat.blt (8 * k) (lineOf sp) || Nat.beq ((G.stale >>> (8 * k)) % 256) 0
      | _ => true)
  | _ => true

/-- The bytes of the cells from `k` on that can't be relied on become unknown. -/
def Guard.forget (G : Guard) (b : Nat) : Nat → Nat → SMem → SMem
  | 0, _, m => m
  | n + 1, k, m =>
    match m.raw b k with
    | some (c, f) =>
      G.forget b n (k + 1)
        ⟨m.put b k ((c.1, [0, 1, 2, 3, 4, 5, 6, 7].filter (fun j => !G.valid (8 * k + j) 1) ++ c.2), f), m.written⟩
    | none => G.forget b n (k + 1) m

/-- Before a load of such bytes. -/
def Guard.prepare (g : Cfg) (G : Guard) (S : St) : St :=
  match S.rip, S.regs.get 4 with
  | .code i, some (.p b _) =>
    match ((g.code.get i).bind sem).bind (·.acc) with
    | some x =>
      match (evalE g i S.regs [] x.addr S.B).1 with
      | .p c o =>
        if Nat.beq c b && x.load && !G.readable S.mem b o.toNat x.size && (findUse g S i).isNone then
          { S with mem := G.forget b ((o.toNat + x.size + 7) / 8 - o.toNat / 8) (o.toNat / 8) S.mem }
        else S
      | _ => S
    | none => S
  | _, _ => S

/-- `pickUse` with the bases. -/
def pickAt (g : Cfg) (S : St) : List Use → Option (Use × BaseMap)
  | [] => none
  | u :: r =>
    match basesOf g u S with
    | [] => if fits g S u [] then some (u, []) else pickAt g S r
    | x :: μ => if fits g S u (x :: μ) then some (u, x :: μ) else pickAt g S r

/-- `stepS` and the discipline of the stack together. -/
def stepP (g : Cfg) (S : St) (G : Guard) : Option (St × Guard) :=
  match S.rip with
  | .code i =>
    match (g.uses.get i).bind (pickAt g S) with
    | some (u, μ) =>
      if u.c.entry = i then
        match stepUseAt g u μ S with
        | none => none
        | some S' => guardWith S S' G fun b sp sp' => guardUse g S S' b sp sp' G u μ
      else none
    | none =>
      match g.code.get i with
      | none => none
      | some ins =>
        match sem ins with
        | none => none
        | some μ =>
          match stepMicro g i μ S with
          | none => none
          | some S' => guardWith S S' G fun b sp sp' => guardInstr g i S S' b sp sp' G ins.mn μ
  | _ => none

/-- A step; if it is refused, once more after unreliable bytes have been forgotten. -/
def stepG (g : Cfg) (S : St) (G : Guard) : Option (St × Guard) :=
  match stepP g S G with
  | some x => some x
  | none => stepP g (G.prepare g S) G

def runG (g : Cfg) : Nat → St → Guard → Option (St × Guard)
  | 0, S, G => some (S, G)
  | n + 1, S, G =>
    match stepG g S G with
    | none => none
    | some x => runG g n x.1 x.2

/-! ## Start and end -/

def preVal (nArg : Nat) : Val → Option SV
  | .c v => some (.c v)
  | .ptr b off => some (.p b off)
  | .code j => some (.code j)
  | .inp i => some (if i < nArg then .n i else .pass i)
  | .low i hi => if i < nArg then some (ofSlices [⟨.n i, 0, 16⟩, ⟨.c hi, 0, 48⟩]) else none
  | _ => none

def initPre (nArg : Nat) : List (Place × Val) → Trie SV → SMem → Option (Trie SV × SMem)
  | [], regs, m => some (regs, m)
  | (pl, v) :: r, regs, m =>
    match preVal nArg v with
    | none => none
    | some w =>
      match pl with
      | .reg l => if l < Loc.count then initPre nArg r (regs.set l w) m else none
      | .cell b k => initPre nArg r regs (m.setCell b k w)

def toVal (nArg : Nat) : SV → Val
  | .c v => .c v
  | .p b off => .ptr b off
  | .code j => .code j
  | .pass i => .inp i
  | .n i => if i < nArg then .inp i else .any
  | .cat [⟨.n i, 0, 16⟩] => if i < nArg then .low i 0 else .any
  | .cat [⟨.n i, 0, 16⟩, ⟨.c v, 0, len⟩] => if i < nArg then .low i (v.ext 0 len) else .any
  | _ => .any

def valueAt (S : St) : Place → Option SV
  | .reg l => S.regs.get l
  | .cell b k => S.mem.getCell b k

def outAtoms (S : St) : List Place → Bld → Option (List Atom × Bld)
  | [], B => some ([], B)
  | pl :: r, B =>
    match valueAt S pl with
    | none => none
    | some v =>
      match toAtom v B with
      | none => none
      | some (a, B) =>
        match outAtoms S r B with
        | none => none
        | some (as, B) => some (a :: as, B)

def numberOuts : Nat → List Place → List (Place × Val)
  | _, [] => []
  | j, pl :: r => (pl, .out j) :: numberOuts (j + 1) r

def placeTrie : List Place → Trie Place
  | [] => Trie.empty
  | pl :: r => (placeTrie r).set pl.key pl

/-- The other places that may have changed, with what is known of their contents. -/
def restPost (nArg : Nat) (S : St) (hide : Place → SV → Bool) (outs : Trie Place) : List Place → List (Place × Val)
  | [] => []
  | pl :: r =>
    if outs.get pl.key = some pl then restPost nArg S hide outs r else
      match valueAt S pl with
      | none => restPost nArg S hide outs r
      | some v => (pl, if hide pl v then .any else toVal nArg v) :: restPost nArg S hide outs r

def touched (S : St) : List Place :=
  (List.range Loc.count).map Place.reg ++ S.mem.written.map fun x => Place.cell x.1 x.2

def usesTrie : List Use → Trie (List Use)
  | [] => Trie.empty
  | u :: r => (usesTrie r).set u.c.entry (u :: ((usesTrie r).get u.c.entry).getD [])

def Job.skeleton (j : Job) : Contract := ⟨j.entry, j.regions, j.aligns, j.pre, [], .any, j.pub⟩

def Job.cfg (p : Program) (j : Job) : Cfg :=
  ⟨p, j.skeleton, p.data.length, Trie.ofList p.code, j.skeleton.all p, j.aligns ++ dataAligns 0 p.data, usesTrie j.uses, j.dead, j.entries, j.stride,
    index p.data.length (j.skeleton.all p)⟩

def Job.init (p : Program) (j : Job) : Option St :=
  match initPre j.nArg j.pre Trie.empty (SMem.init p.data) with
  | none => none
  | some (regs, m) => some ⟨regs, m, .code j.entry, Bld.init j.nArg j.want, [], j.path⟩

def Job.finish (j : Job) (S : St) (hide : Place → SV → Bool) : Option (Contract × Fn) :=
  match outAtoms S j.outs S.B with
  | none => none
  | some (outs, B) =>
    let body := B.body
    let pubs := pubNodes j.nArg j.pub body
    if wfBody j.nArg body && j.pub.all (· < j.nArg) && S.leaks.all (Atom.isPub pubs) then
      some (⟨j.entry, j.regions, j.aligns, j.pre, numberOuts 0 j.outs ++ restPost j.nArg S hide (placeTrie j.outs) (touched S),
        toVal j.nArg S.rip, j.pub⟩, ⟨j.nArg, body, outs⟩)
    else none

def Job.finishG (j : Job) (x : St × Guard) : Option (Contract × Fn) :=
  match j.finish x.1 (x.2.hide x.1) with
  | some r => if x.2.final x.1 r.1 then some r else none
  | none => none

def check0 (p : Program) (j : Job) : Option (Contract × Fn) :=
  if j.regions.all (fun r => Nat.ble p.data.length r.base) then
    match j.init p with
    | none => none
    | some S =>
      match runG (j.cfg p) j.steps S (.init j S) with
      | none => none
      | some x => j.finishG x
  else none

def smallVal : Val → Bool
  | .ptr b _ => Nat.blt b codeBase
  | _ => true

/-- The contract names no reserved base. -/
def small (p : Program) (c : Contract) : Bool :=
  Nat.ble p.data.length codeBase && c.regions.all (fun r => Nat.blt r.base codeBase) &&
    c.aligns.all (fun a => Nat.blt a.1 codeBase) && c.pre.all (fun e => smallVal e.2) &&
    c.post.all (fun e => smallVal e.2) && smallVal c.exit

/-- The symbolic executor: a contract for the job and the function that the code computes. -/
def check (p : Program) (j : Job) : Option (Contract × Fn) :=
  match check0 p j with
  | some r => if small p r.1 && r.1.wellFormed p then some r else none
  | none => none

end Isa.Sym
