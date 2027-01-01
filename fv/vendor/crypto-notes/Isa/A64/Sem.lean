import Isa.Instr
/-!
# Meaning of the AArch64 instructions (trusted; tested against processors)

The registers live in the locations of the common machine (`Loc`): the stack pointer in lane 5 of register 31,
away from x86's `rsp` (4), so that the executor's rules for the x86 stack (`Sym.Guard`) do not apply; the flags N, Z, C, V on `sf`, `zf`, `cf`, `of`, with C as Arm
defines it (after a subtraction it is set when no borrow occurred); FPCR on `mxcsr`; general register `n` in the
top lane of vector register `n` (`Loc.v n 7`, unused by both architectures' vectors); FPSR and PSTATE.DIT in
lanes 7 and 6 of register 31; the 128 bits of vector register `n` in `Loc.v n 0` and `Loc.v n 1`. A write
to a vector register clears lanes 2 and 3 as well, as the architecture clears the upper bits of an SVE register.

An instruction makes at most one memory access.  Forms that the architecture calls unpredictable (a load
that writes back into its own base, a pair load into one register twice) have no meaning here.  Floating-point
instructions fault unless FPCR is 0 (round to nearest, no flushing, no default NaN) and every value is a zero or
a normal number, as on x86 with MXCSR, and they leave FPSR unknown (they may raise its cumulative flags).  An access whose base is the stack pointer faults unless it is a multiple
of 16, as Linux sets the architecture's check of stack alignment.  A write to FPCR faults here unless it sets
only the bits AHP, DN, FZ and RMode (those that every core keeps); a write to FPSR keeps the bits that it defines.
-/
namespace Isa.A64
open Core

/-- General register `n` (0 .. 30). -/
def xLoc (n : Nat) : Loc := Loc.v n 7
def spLoc : Loc := Loc.v 31 5
def fpsrLoc : Loc := Loc.v 31 7
def ditLoc : Loc := Loc.v 31 6
def nLoc : Loc := Loc.sf
def zLoc : Loc := Loc.zf
def cLoc : Loc := Loc.cf
def vLoc : Loc := Loc.of
def fpcrLoc : Loc := Loc.mxcsr

def width (sf : Bool) : Nat := if sf then 64 else 32

/-- The value of a general register (31: zero; 32: the stack pointer), seen with `w` bits. -/
def rd (w : Nat) (r : Reg) : Option E :=
  if r == 31 then some (.c 0)
  else if r == 32 then some ((E.reg spLoc).trunc w)
  else if r < 31 then some ((E.reg (xLoc r)).trunc w) else none

/-- A write of `w` bits (the rest is cleared); to the zero register it is dropped. -/
def wr (w : Nat) (r : Reg) (v : E) : Option (List (Loc × E)) :=
  if r == 31 then some []
  else if r == 32 then (if w == 64 then some [(spLoc, v)] else none)
  else if r < 31 then some [(xLoc r, v.trunc w)] else none

/-- "Not" of a value that is 0 or 1, written so that two of them cancel (`Sym.mkOp`). -/
def flagNot (e : E) : E := .op2 .ltu e (.c 1)

def Cond.holds : Cond → E
  | .eq => .reg zLoc
  | .ne => flagNot (.reg zLoc)
  | .cs => .reg cLoc
  | .cc => flagNot (.reg cLoc)
  | .mi => .reg nLoc
  | .pl => flagNot (.reg nLoc)
  | .vs => .reg vLoc
  | .vc => flagNot (.reg vLoc)
  | .hi => .and (.reg cLoc) (flagNot (.reg zLoc))
  | .ls => flagNot (.and (.reg cLoc) (flagNot (.reg zLoc)))
  | .ge => flagNot (.xor (.reg nLoc) (.reg vLoc))
  | .lt => .xor (.reg nLoc) (.reg vLoc)
  | .gt => .and (flagNot (.reg zLoc)) (flagNot (.xor (.reg nLoc) (.reg vLoc)))
  | .le => flagNot (.and (flagNot (.reg zLoc)) (flagNot (.xor (.reg nLoc) (.reg vLoc))))
  | .al | .nv => .c 1

def Cond.invert : Cond → Cond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .mi => .pl | .pl => .mi | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge | .gt => .le | .le => .gt | .al => .nv | .nv => .al

def ext (e : Extend) (a : E) : E :=
  match e with
  | .uxtb => a.ext 0 8 | .uxth => a.ext 0 16 | .uxtw => a.ext 0 32 | .uxtx => a
  | .sxtb => a.sext 8 | .sxth => a.sext 16 | .sxtw => a.sext 32 | .sxtx => a

/-- A `w`-bit value (zero above) shifted by a constant `k < w`, in `w` bits. -/
def shifted (w : Nat) (s : Shift) (a : E) (k : Nat) : E :=
  if k == 0 then a else
  match s with
  | .lsl => (a.shl k).trunc w
  | .lsr => a.shr k
  | .asr => (E.op2 .sar (a.sext w) (.nat k)).trunc w
  | .ror => (E.or (a.shr k) (a.shl (w - k))).trunc w

def src (w : Nat) : Src → Option E
  | .imm v => if v.toNat < 2 ^ w then some (.c v) else none
  | .reg m s k => do
      if w ≤ k || m == 32 then none else
      shifted w s (← rd w m) k
  | .ext m e k => do
      if 4 < k then none else
      let wide := match e with | .uxtx | .sxtx => 64 | _ => 32
      let a ← rd wide m
      some ((ext e a).shl k |>.trunc w)

/-- N and Z of a `w`-bit result. -/
def nz (w : Nat) (v : E) : List (Loc × E) := [(nLoc, v.ext (w - 1) 1), (zLoc, .op1 .eqz (v.trunc w))]

def addFlags (w : Nat) (a b c v : E) : List (Loc × E) :=
  nz w v ++ [(cLoc, .op (.carry w) a b c), (vLoc, .op (.ovfAdd w) a b c)]

/-- A subtraction a - b - borrow: C is set when there is no borrow. -/
def subFlags (w : Nat) (a b bw v : E) : List (Loc × E) :=
  nz w v ++ [(cLoc, flagNot (.op (.borrow w) a b bw)), (vLoc, .op (.ovfSub w) a b bw)]

def bitMask (n : Nat) : W := BitVec.ofNat 64 (2 ^ n - 1)

/-- The bits of a word in reverse order (`w` bits). -/
def reverseBits (w : Nat) (a : E) : E :=
  (List.range w).foldl (fun acc i => .or acc ((a.ext i 1).shl (w - 1 - i))) (.c 0)

/-- Bytes reversed within each group of `g` bytes of a `w`-bit word. -/
def reverseBytes (w g : Nat) (a : E) : E :=
  (List.range (w / 8)).foldl (fun acc i =>
    let grp := i / g * g
    .or acc ((a.ext (8 * i) 8).shl (8 * (grp + (g - 1 - (i - grp)))))) (.c 0)

/-! ## Addresses -/

def base (n : Reg) : Option E := if n == 32 then some (.reg spLoc) else if n < 31 then some (.reg (xLoc n)) else none

/-- The address of an access, the write-back, and what an access through the stack pointer requires. -/
def Addr.eval : Addr → Option (E × List (Loc × E) × List E)
  | .off n d => do some (.add (← base n) (.c (BitVec.ofInt 64 d)), [], req n)
  | .pre n d => do
      let a := E.add (← base n) (.c (BitVec.ofInt 64 d))
      some (a, [(if n == 32 then spLoc else xLoc n, a)], req n)
  | .post n d => do
      let b ← base n
      some (b, [(if n == 32 then spLoc else xLoc n, .add b (.c (BitVec.ofInt 64 d)))], req n)
  | .idx n m e k => do
      if 4 < k then none else
      let wide := match e with | .uxtx | .sxtx => 64 | _ => 32
      some (.add (← base n) ((ext e (← rd wide m)).shl k), [], req n)
where req (n : Reg) : List E := if n == 32 then [.op1 .eqz (.and (.reg spLoc) (.c 15))] else []

def Addr.base : Addr → Reg
  | .off n _ | .pre n _ | .post n _ | .idx n .. => n

def Addr.writes : Addr → Bool
  | .pre .. | .post .. => true
  | _ => false

/-- A load into the general registers `ts` (the words `vs` of the access); no register twice, none the base
that is written back. -/
def loadInto (a : Addr) (size : Nat) (ts : List (Reg × E)) : Option Micro := do
  let (addr, wb, rq) ← a.eval
  if a.writes && ts.any (·.1 == a.base) then none else
  if ¬ ((ts.map (·.1)).filter (· != 31)).Nodup then none else
  let sets ← ts.mapM fun (t, v) => wr 64 t v
  some { acc := some { addr, size, load := true }, sets := wb ++ sets.flatten, require := rq }

def storeFrom (a : Addr) (size : Nat) (ws : List E) : Option Micro := do
  let (addr, wb, rq) ← a.eval
  some { acc := some { addr, size, store := ws }, sets := wb, require := rq }

/-! ## Vectors -/

def lane (v l : Nat) : E := .reg (Loc.v v l)

/-- Element `j` of `esize` bits of a vector register. -/
def el (v esize j : Nat) : E :=
  if esize == 64 then lane v j else (lane v (j * esize / 64)).ext (j * esize % 64) esize

def orAll : List E → E
  | [] => .c 0
  | [e] => e
  | e :: r => e.or (orAll r)

/-- Lane `l` of a vector whose elements of `esize` bits are `f`. -/
def pack (esize : Nat) (f : Nat → E) (l : Nat) : E :=
  if esize == 64 then f l
  else orAll ((List.range (64 / esize)).map fun t => ((f (l * (64 / esize) + t)).trunc esize).shl (t * esize))

/-- A write of `bits` (64 or 128) to vector register `d`; lanes above are cleared. -/
def vset (d bits : Nat) (lane : Nat → E) : List (Loc × E) :=
  (List.range 4).map fun l => (Loc.v d l, if l * 64 < bits then lane l else .c 0)

def Arr.bits (r : Arr) : Nat := r.esize * r.count

def Arr.ok (r : Arr) : Bool := (r.esize == 8 || r.esize == 16 || r.esize == 32 || r.esize == 64) && (r.bits == 64 || r.bits == 128)

def vwrite (r : Arr) (d : Nat) (f : Nat → E) : Option Micro :=
  if r.ok && d < 32 then some { sets := vset d r.bits (pack r.esize f) } else none

/-- An all-ones or zero element of `w` bits from a condition that is 0 or 1. -/
def maskOf (w : Nat) (c : E) : E := (E.sub (.c 0) c).trunc w

def fok (a b c : E) (np nc : Bool) : E := .op (.fmaOk np nc) a b c

def one : E := .c 0x3ff0000000000000
def negZero : E := .c 0x8000000000000000

/-- `v`, or `top` where both `w`-bit factors are -2^(w-1): the one case in which a doubled product leaves its range. -/
def unlessLeast (w : Nat) (a b top v : E) : E :=
  let least := fun (x : E) => E.op1 .eqz (.xor x (.nat (2 ^ (w - 1))))
  .mux (least b) (.mux (least a) top v) v

/-- (2 a b + r 2^(w-1)) >> w, written as (a b + r 2^(w-2)) >> (w-1), which a word holds for w ≤ 32. -/
def doubledHigh (w : Nat) (round : Bool) (p : E) : E :=
  .op2 .sar (if round then .add p (.nat (2 ^ (w - 2))) else p) (.nat (w - 1))

/-- Saturating instructions may set FPSR.QC; the model leaves FPSR unspecified. -/
def saturates : V3 → Bool
  | .sqdmulh | .sqrdmulh => true
  | _ => false

/-- The integer forms on elements of at most 32 bits, whose exact results a word holds. -/
def v3narrow (op : V3) (w : Nat) (a b : E) : Option E :=
  let p := E.op2 .mul (a.sext w) (b.sext w)
  if 32 < w then none else
  match op with
  | .sqdmulh => if w == 8 then none else some (unlessLeast w a b (.nat (2 ^ (w - 1) - 1)) (doubledHigh w false p))
  | .sqrdmulh => if w == 8 then none else some (unlessLeast w a b (.nat (2 ^ (w - 1) - 1)) (doubledHigh w true p))
  | .uhadd => some (.op2 .sar (.add a b) (.c 1))
  | .umax => some (.mux (.op2 .ltu a b) b a)
  | .umin => some (.mux (.op2 .ltu a b) a b)
  | _ => none

/-- Three operands of one arrangement, element by element: the result and what it requires. -/
def v3el (op : V3) (w : Nat) (a b d : E) : Option (E × List E) :=
  match op with
  | .add => some (.add a b, [])
  | .sub => some (.sub a b, [])
  | .mul => if w == 64 then none else some (.op2 .mul a b, [])
  | .mla => if w == 64 then none else some (.add d (.op2 .mul a b), [])
  | .mls => if w == 64 then none else some (.sub d (.op2 .mul a b), [])
  | .and => some (.and a b, [])
  | .orr => some (.or a b, [])
  | .eor => some (.xor a b, [])
  | .bic => some (.and a (E.not b), [])
  | .orn => some (.or a (E.not b), [])
  | .bsl => some (.or (.and d a) (.and (E.not d) b), [])
  | .bit => some (.or (.and b a) (.and (E.not b) d), [])
  | .bif => some (.or (.and (E.not b) a) (.and b d), [])
  | .cmeq => some (maskOf w (.op1 .eqz (.xor a b)), [])
  | .cmhi => some (maskOf w (.op2 .ltu b a), [])
  | .cmhs => some (maskOf w (flagNot (.op2 .ltu a b)), [])
  | .cmgt => some (maskOf w (.op2 .lts (b.sext w) (a.sext w)), [])
  | .cmge => some (maskOf w (flagNot (.op2 .lts (a.sext w) (b.sext w))), [])
  | .cmtst => some (maskOf w (flagNot (.op1 .eqz (.and a b))), [])
  | .sqdmulh | .sqrdmulh | .uhadd | .umax | .umin => (v3narrow op w a b).map (·, [])
  | .fadd => if w == 64 then some (.op (.fma false false) a one b, [fok a one b false false]) else none
  | .fsub => if w == 64 then some (.op (.fma false true) a one b, [fok a one b false true]) else none
  | .fmul => if w == 64 then some (.op (.fma false false) a b negZero, [fok a b negZero false false]) else none
  | .fmla => if w == 64 then some (.op (.fma false false) a b d, [fok a b d false false]) else none
  | .fmls => if w == 64 then some (.op (.fma true false) a b d, [fok a b d true false]) else none
  | _ => none

def isFloat : V3 → Bool
  | .fadd | .fsub | .fmul | .fmla | .fmls => true
  | _ => false

/-- The signed `w`-bit value `a` shifted right by `k` (at least 1), rounded: (a + 2^(k-1)) >> k, in full precision. -/
def roundSar (w : Nat) (a k : E) : E :=
  let s := a.sext w
  E.mux (E.op2 .ltu (.nat w) k) (.c 0) (.add (E.op2 .sar s k) (.and (E.op2 .shr s (.sub k (.c 1))) (.c 1)))

/-- Signed rounding shifts by a register (srshl): a negative count shifts right with rounding. -/
def vsrshl (w : Nat) (a b : E) : E :=
  let c := (b.ext 0 8).sext 8
  E.mux (E.op2 .lts c (.c 0)) (roundSar w a (.sub (.c 0) c)) (E.op2 .shl a (c.ext 0 8)) |>.trunc w

/-- Shifts by a register, element by element: the low byte of `b` is a signed count. -/
def vshl (signed : Bool) (w : Nat) (a b : E) : E :=
  let c := (b.ext 0 8).sext 8
  let neg := E.op2 .lts c (.c 0)
  let left := E.op2 .shl a (c.ext 0 8)
  let right := if signed then E.op2 .sar (a.sext w) (.sub (.c 0) c) else E.op2 .shr a (.sub (.c 0) c)
  (E.mux neg right left).trunc w

def permute (op : V3) (r : Arr) (n m j : Nat) : Option E :=
  let half := r.count / 2
  let k := j / 2
  match op with
  | .zip1 => some (if j % 2 == 0 then el n r.esize k else el m r.esize k)
  | .zip2 => some (if j % 2 == 0 then el n r.esize (half + k) else el m r.esize (half + k))
  | .uzp1 => some (if j < half then el n r.esize (2 * j) else el m r.esize (2 * (j - half)))
  | .uzp2 => some (if j < half then el n r.esize (2 * j + 1) else el m r.esize (2 * (j - half) + 1))
  | .trn1 => some (if j % 2 == 0 then el n r.esize j else el m r.esize (j - 1))
  | .trn2 => some (if j % 2 == 0 then el n r.esize (j + 1) else el m r.esize j)
  | .addp => some (if j < half then E.add (el n r.esize (2 * j)) (el n r.esize (2 * j + 1))
                   else E.add (el m r.esize (2 * (j - half))) (el m r.esize (2 * (j - half) + 1)))
  | _ => none

def vthree (op : V3) (r : Arr) (d n m : Nat) : Option Micro := do
  if !(d < 32 && n < 32 && m < 32) then none else
  if isFloat op && r.esize != 64 then none else
  match op with
  | .ushl => vwrite r d fun j => vshl false r.esize (el n r.esize j) (el m r.esize j)
  | .sshl => vwrite r d fun j => vshl true r.esize (el n r.esize j) (el m r.esize j)
  | .srshl => vwrite r d fun j => vsrshl r.esize (el n r.esize j) (el m r.esize j)
  | .zip1 | .zip2 | .uzp1 | .uzp2 | .trn1 | .trn2 | .addp => do
      let fs ← (List.range r.count).mapM (permute op r n m)
      vwrite r d fun j => fs.getD j (.c 0)
  -- bitwise operations do not depend on the arrangement: two (or one) 64-bit lanes; bsl, bit and bif as tern 202 (a ? b : c)
  | .and | .orr | .eor | .bic | .orn | .bsl | .bit | .bif =>
      let f : Nat → E := fun l =>
        let (a, b, c) := (lane n l, lane m l, lane d l)
        match op with
        | .and => .and a b | .orr => .or a b | .eor => .xor a b
        | .bic => .and a (E.not b) | .orn => .or a (E.not b)
        | .bsl => .op (.tern 202) c a b | .bit => .op (.tern 202) b a c | _ => .op (.tern 202) b c a
      some { sets := vset d r.bits f }
  | _ => do
      let es ← (List.range r.count).mapM fun j => v3el op r.esize (el n r.esize j) (el m r.esize j) (el d r.esize j)
      let μ ← vwrite r d fun j => (es.getD j (.c 0, [])).1
      let rq := es.flatMap (·.2)
      some (if isFloat op then { μ with require := .op1 .eqz (.reg fpcrLoc) :: rq, undef := [fpsrLoc] } else { μ with require := rq, undef := if saturates op then [fpsrLoc] else [] })

/-- By element: the second source is element `i` of `m`. -/
def vthreeEl (op : V3) (r : Arr) (d n m i : Nat) : Option Micro := do
  if !(d < 32 && n < 32 && m < 32 && i < 128 / r.esize) then none else
  if r.esize == 16 && 16 ≤ m then none else
  match op with
  | .mul | .mla | .mls | .fmul | .fmla | .fmls | .sqdmulh | .sqrdmulh =>
    if isFloat op != (r.esize == 64) then none else
    let es ← (List.range r.count).mapM fun j => v3el op r.esize (el n r.esize j) (el m r.esize i) (el d r.esize j)
    let μ ← vwrite r d fun j => (es.getD j (.c 0, [])).1
    let rq := es.flatMap (·.2)
    some (if isFloat op then { μ with require := .op1 .eqz (.reg fpcrLoc) :: rq, undef := [fpsrLoc] } else { μ with require := rq, undef := if saturates op then [fpsrLoc] else [] })
  | _ => none

/-- Widening: `r` is the arrangement of the destination; sources have elements of half its size. -/
def longEl (op : VLong) (w : Nat) (a b d : E) : E :=
  let h := w / 2
  let ua := a.ext 0 h
  let ub := b.ext 0 h
  let sa := (a.ext 0 h).sext h
  let sb := (b.ext 0 h).sext h
  match op with
  | .umull => .op2 .mul ua ub
  | .smull => .op2 .mul sa sb
  | .umlal => .add d (.op2 .mul ua ub)
  | .smlal => .add d (.op2 .mul sa sb)
  | .umlsl => .sub d (.op2 .mul ua ub)
  | .smlsl => .sub d (.op2 .mul sa sb)
  | .uaddl => .add ua ub
  | .saddl => .add sa sb
  | .usubl => .sub ua ub
  | .ssubl => .sub sa sb
  | .uaddw => .add a ub
  | .saddw => .add a sb
  | .usubw => .sub a ub
  | .ssubw => .sub a sb

def wideFirst : VLong → Bool
  | .uaddw | .saddw | .usubw | .ssubw => true
  | _ => false

def vlong (op : VLong) (upper : Bool) (r : Arr) (d n m : Nat) (i : Option Nat) : Option Micro := do
  if !(r.bits == 128 && r.esize ≥ 16 && d < 32 && n < 32 && m < 32) then none else
  let h := r.esize / 2
  let off := if upper then r.count else 0
  if let some k := i then
    if h == 16 && 16 ≤ m then none
    if 128 / h ≤ k then none
  let a := fun j => if wideFirst op then el n r.esize j else el n h (off + j)
  let b := fun j => match i with | some k => el m h k | none => el m h (off + j)
  vwrite r d fun j => (longEl op r.esize (a j) (b j) (el d r.esize j)).trunc r.esize

/-- Elements of `2 w` bits to `w` bits, into the lower half of d or, keeping that, into the upper half. -/
def narrow (upper : Bool) (r : Arr) (d : Nat) (f : Nat → E) : Option Micro :=
  let cnt := 64 / r.esize
  if r.esize > 32 || r.bits != (if upper then 128 else 64) then none else
  some { sets := vset d r.bits (pack r.esize fun j => if upper then (if j < cnt then el d r.esize j else f (j - cnt)) else f j) }

/-- (a + 2^(k-1)) >> k of an unsigned element of `w` bits, for k from 1 to w. -/
def roundU (w : Nat) (a : E) (k : Nat) : E :=
  if w == 64 then .add (a.shr k) ((a.shr (k - 1)).ext 0 1) else (E.add a (.nat (2 ^ (k - 1)))).shr k

/-- Shifts by a constant; `r` is the arrangement of the destination. -/
def vshift (op : VShift) (upper : Bool) (r : Arr) (d n k : Nat) : Option Micro := do
  if !(d < 32 && n < 32) then none else
  let w := r.esize
  match op with
  | .shl => if w ≤ k then none else vwrite r d fun j => (el n w j).shl k
  | .ushr => if k == 0 || w < k then none else vwrite r d fun j => if k == w then .c 0 else (el n w j).shr k
  | .sshr => if k == 0 || w < k then none else vwrite r d fun j => E.op2 .sar ((el n w j).sext w) (.nat (min k (w - 1)))
  | .usra => if k == 0 || w < k then none else vwrite r d fun j => .add (el d w j) (if k == w then .c 0 else (el n w j).shr k)
  | .ssra => if k == 0 || w < k then none else
      vwrite r d fun j => .add (el d w j) (E.op2 .sar ((el n w j).sext w) (.nat (min k (w - 1))))
  | .urshr => if k == 0 || w < k then none else vwrite r d fun j => roundU w (el n w j) k
  | .srsra => if k == 0 || w < k then none else
      vwrite r d fun j => (E.add (el d w j) (roundSar w (el n w j) (.nat k))).trunc w
  | .rshrn =>
      -- r: the narrow destination; the sources twice as wide; unsigned, rounded
      if w > 32 || k == 0 || w < k || r.bits != (if upper then 128 else 64) then none else
      let cnt := 64 / w
      let rnd := fun (a : E) => E.add (a.shr k) ((a.shr (k - 1)).and (.c 1))
      let f := fun j => if upper then (if j < cnt then el d w j else rnd (el n (2 * w) (j - cnt))) else rnd (el n (2 * w) j)
      some { sets := vset d r.bits (pack w f) }
  | .sli => if w ≤ k then none else
      vwrite r d fun j => .or ((el n w j).shl k) (.and (el d w j) (.c (bitMask k)))
  | .sri => if k == 0 || w < k then none else
      vwrite r d fun j => .or (if k == w then .c 0 else (el n w j).shr k) (.and (el d w j) (.c (BitVec.ofNat 64 ((2 ^ w - 1) - (2 ^ (w - k) - 1)))))
  | .ushll | .sshll =>
      if r.bits != 128 || w < 16 || w / 2 ≤ k then none else
      let off := if upper then r.count else 0
      vwrite r d fun j =>
        let a := el n (w / 2) (off + j)
        (if op == .sshll then a.sext (w / 2) else a).shl k
  | .shrn =>
      -- r: the narrow destination, the lower half of d (or with `2` the upper half); sources twice as wide
      if w > 32 || k == 0 || w < k || r.bits != (if upper then 128 else 64) then none else
      let cnt := 64 / w
      let f := fun j => if upper then (if j < cnt then el d w j else (el n (2 * w) (j - cnt)).shr k)
                        else (el n (2 * w) j).shr k
      some { sets := vset d r.bits (pack w f) }

def vunary (op : VUnary) (upper : Bool) (r : Arr) (d n : Nat) : Option Micro := do
  if !(d < 32 && n < 32) then none else
  let w := r.esize
  match op with
  | .neg => vwrite r d fun j => .sub (.c 0) (el n w j)
  | .not => if w != 8 then none else vwrite r d fun j => E.not (el n w j)
  | .abs => vwrite r d fun j => .mux ((el n w j).ext (w - 1) 1) (.sub (.c 0) (el n w j)) (el n w j)
  | .cnt => if w != 8 then none else vwrite r d fun j => .op1 .popcnt (el n w j)
  | .rev64 => if w == 64 then none else vwrite r d fun j => el n w (j / (64 / w) * (64 / w) + (64 / w - 1 - j % (64 / w)))
  | .rev32 => if w ≥ 32 then none else vwrite r d fun j => el n w (j / (32 / w) * (32 / w) + (32 / w - 1 - j % (32 / w)))
  | .rev16 => if w != 8 then none else vwrite r d fun j => el n w (j / 2 * 2 + (1 - j % 2))
  | .cmeq0 => vwrite r d fun j => maskOf w (.op1 .eqz (el n w j))
  | .cmlt0 => vwrite r d fun j => maskOf w ((el n w j).ext (w - 1) 1)
  | .cmge0 => vwrite r d fun j => maskOf w (flagNot ((el n w j).ext (w - 1) 1))
  | .cmgt0 => vwrite r d fun j => maskOf w (.op2 .lts (.c 0) ((el n w j).sext w))
  | .xtn =>
      -- r: the narrow destination
      if w > 32 || r.bits != (if upper then 128 else 64) then none else
      let cnt := 64 / w
      some { sets := vset d r.bits (pack w fun j => if upper && j < cnt then el d w j else el n (2 * w) (if upper then j - cnt else j)) }
  | .uaddlp => if w < 16 then none else vwrite r d fun j => .add (el n (w / 2) (2 * j)) (el n (w / 2) (2 * j + 1))
  | .uadalp => if w < 16 then none else vwrite r d fun j => .add (el d w j) (.add (el n (w / 2) (2 * j)) (el n (w / 2) (2 * j + 1)))
  | .fneg => if w != 64 then none else      -- under FPCR.AH a NaN keeps its sign
      (vwrite r d fun j => .xor (el n w j) negZero).map fun μ => { μ with require := [.op1 .eqz (.reg fpcrLoc)] }

/-- The result has the size of the elements, or twice that for uaddlv; the rest of d is cleared. -/
def across (op : VAcross) (r : Arr) (d n : Nat) : Option Micro :=
  let es := (List.range r.count).map (el n r.esize)
  let f : E → E → E := match op with
    | .uaddlv => .add
    | .umaxv => fun a b => .mux (.op2 .ltu a b) b a
  if !(d < 32 && n < 32 && r.ok) || r.count < 4 then none else
  some { sets := vset d 64 fun _ => es.tail.foldl f (es.headD (.c 0)) }

/-- Element `j` of `w` bits of the loaded bytes. -/
def loaded (w j : Nat) : E := if w == 64 then .m j else (E.m (j * w / 64)).ext (j * w % 64) w

/-- Two or three different registers, and an address without an index. -/
def structures (ts : List Nat) (a : Addr) : Bool :=
  2 ≤ ts.length && ts.length ≤ 3 && ts.all (· < 32) && decide ts.Nodup && !(a matches .idx ..) && !(a matches .pre ..)

/-- `n` elements of `w` bits in a row, as words. -/
def wordsOfElements (w n : Nat) (f : Nat → E) : List E :=
  (List.range ((n * w + 63) / 64)).map (pack w fun j => if j < n then f j else .c 0)

/-- `tbl`: bytes of the table registers by index, zero for an index out of range; `tbx` keeps `d` there. -/
def table (tbx : Bool) (q : Bool) (d : Nat) (ts : List Nat) (m : Nat) : Option Micro :=
  if ts.isEmpty || 4 < ts.length || !(ts.all (· < 32)) || 32 ≤ m || 32 ≤ d then none else
  let words : List Core.Src := ts.flatMap fun t => [.loc (Loc.v t 0), .loc (Loc.v t 1)]
  let n := 16 * ts.length
  let byte := fun (j : Nat) =>
    let x := (lane m (j / 8)).ext (8 * (j % 8)) 8
    let got := (E.op2 .shr (.sel (x.shr 3) words) ((x.ext 0 3).shl 3)).ext 0 8
    let inRange := E.op2 .ltu x (.nat n)
    E.mux inRange got (if tbx then (lane d (j / 8)).ext (8 * (j % 8)) 8 else .c 0)
  some { sets := vset d (if q then 128 else 64) (pack 8 byte) }

/-! ## SVE

A z register of `vl` bits (128 or 256) is `Loc.v n 0 ..`, a predicate `Loc.v n 4` (bit `j` for byte `j` of a vector; an
element of `e` bits is active when the bit of its lowest byte is set).  A write clears the lanes above `vl`, as a NEON
write does.  A load under a predicate is modelled as an access of the whole range.

Code may also be read for any vector length (`anyVl`).  Then only forms that work element by element have a meaning: the low 128 bits are as
at 128 bits, and lanes 2 and 3, which stand for all the bits above, are unknown. -/

def pl (g : Nat) : E := .reg (Loc.v g 4)

def active (g esize j : Nat) : E := (pl g).ext (esize / 8 * j) 1

def vlOk (vl : Nat) : Bool := vl == 128 || vl == 256

def zwrite (vl esize d : Nat) (f : Nat → E) : Option Micro :=
  if vlOk vl && 32 > d && (esize == 8 || esize == 16 || esize == 32 || esize == 64) then some { sets := vset d vl (pack esize f) } else none

/-- The bits of a predicate with the first `k` elements of `esize` bits active. -/
def ptrueBits (esize k : Nat) : W := BitVec.ofNat 64 ((List.range k).foldl (fun a i => a + 2 ^ (esize / 8 * i)) 0)

def fpz (r : List E) : List E := .op1 .eqz (.reg fpcrLoc) :: r

/-- (2 a b + 2^63) >> 64 of signed words, modulo 2^64.  It is 2^63, one more than a signed word holds, only for a = b = -2^63. -/
def rdmulh (a b : E) : E :=
  let lo := E.op2 .mul a b
  let hi := E.add (.op2 .smulh a b) (.op (.carry 64) lo (.c 0x4000000000000000) (.c 0))
  .or (hi.shl 1) ((E.add lo (.c 0x4000000000000000)).shr 63)

def bothLeast (a b : E) : E := .op1 .eqz (.or (.xor a (.c 0x8000000000000000)) (.xor b (.c 0x8000000000000000)))

/-- `d` plus that number, saturated to a signed word. -/
def rdmlah (d a b : E) : E :=
  let q := rdmulh a b
  E.mux (.xor (.op (.ovfAdd 64) d q (.c 0)) (bothLeast a b)) (.add (.c 0x7fffffffffffffff) (d.shr 63)) (.add d q)

def zsemAt (i : Ins) (ops : List Operand) : Option Micro :=
  match i with
  | .ptrue vl p esize pat => do
      if !vlOk vl || 16 ≤ p || !(esize == 8 || esize == 16 || esize == 32 || esize == 64) then none else
      let n := vl / esize
      let k := if pat == 0 then n else if pat ≤ n then pat else 0
      some { sets := [(Loc.v p 4, .c (ptrueBits esize k))] }
  | .pfalse p => if 16 ≤ p then none else some { sets := [(Loc.v p 4, .c 0)] }
  | .plogic op d g n m => do
      if 16 ≤ d || 16 ≤ g || 16 ≤ n || 16 ≤ m then none else
      let v : E := match op with
        | .and => .and (pl n) (pl m) | .bic => .and (pl n) (E.not (pl m)) | .orr => .or (pl n) (pl m) | .eor => .xor (pl n) (pl m)
      some { sets := [(Loc.v d 4, .and (pl g) v)] }
  | .zload vl op t g a => do
      if !vlOk vl || 32 ≤ t || 16 ≤ g then none else
      if a.writes then none else
      let (addr, _, rq) ← a.eval
      let (size, f) : Nat × (Nat → E) := match op with
        | .ld1d => (vl / 8, fun j => E.mux (active g 64 j) (.m j) (.c 0))
        | .ld1rd => (8, fun j => E.mux (active g 64 j) (.m 0) (.c 0))
        | .ld1rsb => (1, fun j => E.mux (active g 64 j) ((E.m 0).sext 8) (.c 0))
        | .ld1rb => (1, fun j => E.mux (active g 64 j) (E.m 0) (.c 0))
        | .ld1rqd => (16, fun j => E.mux (active g 64 (j % 2)) (.m (j % 2)) (.c 0))
      some { acc := some { addr, size, load := true }, sets := vset t vl (pack 64 f), require := rq }
  | .zldr vl t a => do
      if !vlOk vl || 32 ≤ t || a.writes then none else
      let (addr, _, rq) ← a.eval
      some { acc := some { addr, size := vl / 8, load := true }, sets := vset t vl (fun l => E.m l), require := rq }
  | .zstr vl t a => do
      if !vlOk vl || 32 ≤ t || a.writes then none else
      storeFrom a (vl / 8) ((List.range (vl / 64)).map (lane t))
  | .pldr vl p a => do
      if !vlOk vl || 16 ≤ p || a.writes then none else
      let (addr, _, rq) ← a.eval
      some { acc := some { addr, size := vl / 64, load := true }, sets := [(Loc.v p 4, .m 0)], require := rq }
  | .pstr vl p a => do
      if !vlOk vl || 16 ≤ p || a.writes then none else
      storeFrom a (vl / 64) [pl p]
  | .z3 vl op esize d n m => do
      if 32 ≤ n || 32 ≤ m then none else
      let r : Arr := ⟨esize, vl / esize⟩
      let e := fun (x j : Nat) => el x esize j
      match op with
      | .add => zwrite vl esize d fun j => .add (e n j) (e m j)
      | .sub => zwrite vl esize d fun j => .sub (e n j) (e m j)
      | .mul => zwrite vl esize d fun j => .op2 .mul (e n j) (e m j)
      | .smulh => if esize != 64 then none else zwrite vl 64 d fun j => .op2 .smulh (e n j) (e m j)
      | .umulh => if esize != 64 then none else zwrite vl 64 d fun j => .op2 .umulh (e n j) (e m j)
      | .sqrdmulh => if esize != 64 then none else zwrite vl 64 d fun j => rdmlah (.c 0) (e n j) (e m j)
      | .sqrdmlah => if esize != 64 then none else zwrite vl 64 d fun j => rdmlah (e d j) (e n j) (e m j)
      | .and => zwrite vl 64 d fun j => .and (lane n j) (lane m j)
      | .orr => zwrite vl 64 d fun j => .or (lane n j) (lane m j)
      | .eor => zwrite vl 64 d fun j => .xor (lane n j) (lane m j)
      | .bic => zwrite vl 64 d fun j => .and (lane n j) (E.not (lane m j))
      | .fadd | .fsub => do
          if esize != 64 then none else
          let μ ← zwrite vl 64 d fun j => .op (.fma false (op == .fsub)) (e n j) one (e m j)
          some { μ with require := fpz ((List.range (vl / 64)).map fun j => fok (e n j) one (e m j) false (op == .fsub)), undef := [fpsrLoc] }
      | .trn1 | .trn2 | .zip1 | .zip2 | .uzp1 | .uzp2 => do
          let v3 : V3 := match op with | .trn1 => .trn1 | .trn2 => .trn2 | .zip1 => .zip1 | .zip2 => .zip2 | .uzp1 => .uzp1 | _ => .uzp2
          let fs ← (List.range r.count).mapM (permute v3 r n m)
          zwrite vl esize d fun j => fs.getD j (.c 0)
  | .zp vl op esize d g n m => do
      if 32 ≤ n || 32 ≤ m || 16 ≤ g then none else
      let e := fun (x j : Nat) => el x esize j
      let keep := fun (j : Nat) (v : E) => E.mux (active g esize j) v (e d j)
      let float := op == .fmla || op == .fmls || op == .scvtf
      if float && esize != 64 then none else
      let μ ← match op with
        | .add => zwrite vl esize d fun j => keep j (.add (e d j) (e m j))
        | .sub => zwrite vl esize d fun j => keep j (.sub (e d j) (e m j))
        | .and => zwrite vl esize d fun j => keep j (.and (e d j) (e m j))
        | .orr => zwrite vl esize d fun j => keep j (.or (e d j) (e m j))
        | .eor => zwrite vl esize d fun j => keep j (.xor (e d j) (e m j))
        | .mla => zwrite vl esize d fun j => keep j (.add (e d j) (.op2 .mul (e n j) (e m j)))
        | .mls => zwrite vl esize d fun j => keep j (.sub (e d j) (.op2 .mul (e n j) (e m j)))
        | .mul => zwrite vl esize d fun j => keep j (.op2 .mul (e d j) (e m j))
        | .lsl => zwrite vl esize d fun j => keep j (.op2 .shl (e d j) (e m j))
        | .lsr => zwrite vl esize d fun j => keep j (.op2 .shr (e d j) (e m j))
        | .asr => zwrite vl esize d fun j => keep j (.op2 .sar ((e d j).sext esize) (e m j))
        | .neg => zwrite vl esize d fun j => keep j (.sub (.c 0) (e n j))
        | .fmla => zwrite vl 64 d fun j => keep j (.op (.fma false false) (e n j) (e m j) (e d j))
        | .fmls => zwrite vl 64 d fun j => keep j (.op (.fma true false) (e n j) (e m j) (e d j))
        | .scvtf => zwrite vl 64 d fun j => keep j (.op1 .cvtI2F (e n j))
      if !float then return μ
      let ok := match op with
        | .fmla => (List.range (vl / 64)).map fun j => fok (e n j) (e m j) (e d j) false false
        | .fmls => (List.range (vl / 64)).map fun j => fok (e n j) (e m j) (e d j) true false
        | _ => []
      some { μ with require := fpz ok, undef := [fpsrLoc] }
  | .zshift vl op esize d n k => do
      if 32 ≤ n || esize ≤ k && op == .lsl || k == 0 && op != .lsl || esize < k then none else
      let e := fun (x j : Nat) => el x esize j
      let sr := fun (j : Nat) => if k == esize then E.op2 .sar ((e n j).sext esize) (.nat (esize - 1)) else E.op2 .sar ((e n j).sext esize) (.nat k)
      let ur := fun (j : Nat) => if k == esize then E.c 0 else (e n j).shr k
      match op with
      | .lsl => zwrite vl esize d fun j => (e n j).shl k
      | .lsr => zwrite vl esize d fun j => ur j
      | .asr => zwrite vl esize d fun j => sr j
      | .ssra => zwrite vl esize d fun j => .add (e d j) (sr j)
      | .usra => zwrite vl esize d fun j => .add (e d j) (ur j)
  | .zlogicImm vl op _ d imm => do
      zwrite vl 64 d fun j => match op with | .and => .and (lane d j) (.c imm) | .orr => .or (lane d j) (.c imm) | .eor => .xor (lane d j) (.c imm)
  | .zsel vl esize d g n m => do
      if 32 ≤ n || 32 ≤ m || 16 ≤ g then none else
      zwrite vl esize d fun j => E.mux (active g esize j) (el n esize j) (el m esize j)
  | .zdupEl vl esize d n i => do
      if 32 ≤ n then none else
      zwrite vl esize d fun _ => if i < vl / esize then el n esize i else .c 0
  | .zdupImm vl esize d v => zwrite vl esize d fun _ => .c v
  | .zdupGen vl esize d n => do
      let a ← rd (max 32 esize) n
      zwrite vl esize d fun _ => a
  | .zmov vl d n => if 32 ≤ n then none else zwrite vl 64 d fun j => lane n j
  | .zadr vl esize d n m k => do
      if 32 ≤ n || 32 ≤ m || 3 < k || !(esize == 32 || esize == 64) then none else
      zwrite vl esize d fun j => .add (el n esize j) ((el m esize j).shl k)
  | .ztbl vl tbx esize d n m => do
      if 32 ≤ n || 32 ≤ m || !vlOk vl then none else
      let words : List Core.Src := (List.range (vl / 64)).map fun l => .loc (Loc.v n l)
      let cnt := vl / esize
      zwrite vl esize d fun j =>
        let x := el m esize j
        let got : E := if esize == 64 then .sel x words
          else (E.op2 .shr (.sel (.op2 .shr x (.nat (Nat.log2 (64 / esize)))) words)
                 (.op2 .shl (.and x (.nat (64 / esize - 1))) (.nat (Nat.log2 esize)))).trunc esize
        E.mux (E.op2 .ltu x (.nat cnt)) got (if tbx then el d esize j else .c 0)
  | .zext vl d n m k => do
      if 32 ≤ n || 32 ≤ m || vl / 8 ≤ k then none else
      zwrite vl 8 d fun j => if j + k < vl / 8 then el n 8 (j + k) else el m 8 (j + k - vl / 8)
  | .rdvl vl d k => do
      if !vlOk vl || d == 32 then none else
      some { sets := ← wr 64 d (.c (BitVec.ofInt 64 (k * (vl / 8)))) }
  | .cntd vl d esize k => do
      if !vlOk vl || d == 32 || esize == 0 then none else
      some { sets := ← wr 64 d (.nat (vl / esize * k)) }
  | .zarithImm vl sub esize d imm =>
      zwrite vl esize d fun j => if sub then .sub (el d esize j) (.nat imm) else .add (el d esize j) (.nat imm)
  | .zdupQ vl d n i => if 32 ≤ n then none else zwrite vl 64 d fun j => if i < vl / 128 then lane n (2 * i + j % 2) else .c 0
  | .zfmaEl vl sub d n m i => do
      if 32 ≤ n || 16 ≤ m || 2 ≤ i then none else
      let b := fun (j : Nat) => lane m (j / 2 * 2 + i)
      let μ ← zwrite vl 64 d fun j => .op (.fma sub false) (lane n j) (b j) (lane d j)
      some { μ with require := fpz ((List.range (vl / 64)).map fun j => fok (lane n j) (b j) (lane d j) sub false), undef := [fpsrLoc] }
  | .zcadd vl r270 esize d m =>
      if 32 ≤ m then none else
      zwrite vl esize d fun j =>
        let other := el m esize (if j % 2 == 0 then j + 1 else j - 1)
        if (j % 2 == 0) == r270 then .add (el d esize j) other else .sub (el d esize j) other
  | .zcmpImm vl ne esize d g n imm => do
      if !vlOk vl || 16 ≤ d || 8 ≤ g || 32 ≤ n || !(esize == 8 || esize == 16 || esize == 32 || esize == 64) then none else
      let js := List.range (vl / esize)
      let holds := fun (j : Nat) =>
        let eq := E.op1 .eqz (.xor (el n esize j) (.c (imm &&& bitMask esize)))
        E.and (active g esize j) (if ne then flagNot eq else eq)
      let v := orAll (js.map fun j => (holds j).shl (esize / 8 * j))
      -- N: at the first active element; C: not at the last one
      let atFirst := fun (l : List Nat) => l.foldr (fun j rest => E.mux (active g esize j) (holds j) rest) (.c 0)
      some { sets := [(Loc.v d 4, v), (nLoc, atFirst js), (zLoc, .op1 .eqz v), (cLoc, flagNot (atFirst js.reverse)), (vLoc, .c 0)] }
  | .zsplice vl esize d g m => do
      if 32 ≤ m || 8 ≤ g || esize != 64 then none else
      let js := List.range (vl / esize)
      -- f: the first active element; l: the last one
      zwrite vl esize d fun j =>
        js.foldr (fun f noFirst => E.mux (active g esize f)
          (js.reverse.foldr (fun l rest => if l ≤ f then rest else
              E.mux (active g esize l) (if f + j ≤ l then lane d (f + j) else lane m (j - (l - f + 1))) rest)
            (if j == 0 then lane d f else lane m (j - 1)))
          noFirst) (lane m j)
  | .ptrn vl two esize d n m => do
      if !vlOk vl || 16 ≤ d || 16 ≤ n || 16 ≤ m || !(esize == 8 || esize == 16 || esize == 32 || esize == 64) then none else
      let b := esize / 8
      let part := if two then 1 else 0
      some { sets := [(Loc.v d 4, orAll ((List.range (vl / esize)).map fun j =>
        ((pl (if j % 2 == 0 then n else m)).ext (b * (j / 2 * 2 + part)) b).shl (b * j)))] }
  | _ => none

def zsem (i : Ins) (ops : List Operand) : Option Micro :=
  let low (i : Ins) (d : Nat) := (zsemAt i ops).map fun μ => { μ with sets := μ.sets.take 2, undef := [Loc.v d 2, Loc.v d 3] }
  match i with
  | .ptrue anyVl p e pat => if 0 < pat && pat * e ≤ 128 then zsemAt (.ptrue 128 p e pat) ops else none
  | .z3 anyVl op e d n m => if [.mul, .sqrdmulh, .sqrdmlah].contains op then low (.z3 128 op e d n m) d else none
  | .zp anyVl .mla e d g n m => low (.zp 128 .mla e d g n m) d
  | .zadr anyVl e d n m k => low (.zadr 128 e d n m k) d
  | .zdupImm anyVl e d v => low (.zdupImm 128 e d v) d
  | i => zsemAt i ops

/-! ## The instructions -/

def sem (i : Ins) (ops : List Operand) : Option Micro :=
  match i with
  | .nop | .barrier _ => some {}
  | .udf => none
  | .movw op sf d imm hw => do
      let w := width sf
      if 2 ^ 16 ≤ imm || w ≤ 16 * hw || d == 32 then none else
      let v : W := BitVec.ofNat 64 (imm * 2 ^ (16 * hw))
      let val : E := match op with
        | .movz => .c v
        | .movn => .c ((~~~v) &&& bitMask w)
        | .movk => .or (.and ((E.reg (xLoc d)).trunc w) (.c ((~~~(BitVec.ofNat 64 (0xffff * 2 ^ (16 * hw)))) &&& bitMask w))) (.c v)
      some { sets := ← wr w d val }
  | .addsub sub setf sf d n b => do
      let w := width sf
      -- sp may be a source or destination of the forms with an immediate or an extended register
      let spOk := match b with | .reg .. => false | _ => true
      if (n == 32 || (d == 32 && !setf)) && !spOk then none else
      if d == 32 && setf then none else
      if n == 31 && spOk then none else
      let a ← rd w n
      let c ← src w b
      let v := if sub then E.sub a c else E.add a c
      let fl := if !setf then [] else if sub then subFlags w a c (.c 0) v else addFlags w a c (.c 0) v
      some { sets := (← wr w d v) ++ fl }
  | .adcsbc sub setf sf d n m => do
      let w := width sf
      if n == 32 || m == 32 || d == 32 then none else
      let a ← rd w n
      let b ← rd w m
      if sub then
        let bw := flagNot (.reg cLoc)
        let v := E.op .sbb a b bw
        some { sets := (← wr w d v) ++ (if setf then subFlags w a b bw v else []) }
      else
        let v := E.op .adc a b (.reg cLoc)
        some { sets := (← wr w d v) ++ (if setf then addFlags w a b (.reg cLoc) v else []) }
  | .logic op setf inv sf d n b => do
      let w := width sf
      if n == 32 || (d == 32 && (setf || !(b matches .imm _))) then none else
      let a ← rd w n
      let c ← src w b
      let c := if inv then (E.not c).trunc w else c
      let v := match op with | .and => E.and a c | .orr => E.or a c | .eor => E.xor a c
      if setf && op != .and then none else
      some { sets := (← wr w d v) ++ (if setf then nz w v ++ [(cLoc, .c 0), (vLoc, .c 0)] else []) }
  | .bitfield op sf d n r s => do
      let w := width sf
      if w ≤ r || w ≤ s || d == 32 || n == 32 then none else
      let a ← rd w n
      let v : E := match op with
        | .ubfm => if r ≤ s then a.ext r (s - r + 1) else ((a.ext 0 (s + 1)).shl (w - r)).trunc w
        | .sbfm => if r ≤ s then ((a.ext r (s - r + 1)).sext (s - r + 1)).trunc w else ((a.sext (s + 1)).shl (w - r)).trunc w
        | .bfm =>
          let dst := (E.reg (xLoc d)).trunc w
          if r ≤ s then .or (.and dst (.c ((~~~(bitMask (s - r + 1))) &&& bitMask w))) (a.ext r (s - r + 1))
          else .or (.and dst (.c ((~~~(BitVec.ofNat 64 ((2 ^ (s + 1) - 1) * 2 ^ (w - r)))) &&& bitMask w)))
                   (((a.ext 0 (s + 1)).shl (w - r)).trunc w)
      if op == .bfm && d == 31 then none else
      some { sets := ← wr w d v }
  | .extr sf d n m lsb => do
      let w := width sf
      if w ≤ lsb || d == 32 || n == 32 || m == 32 then none else
      let hi ← rd w n
      let lo ← rd w m
      let v := if lsb == 0 then lo else (E.or (lo.shr lsb) (hi.shl (w - lsb))).trunc w
      some { sets := ← wr w d v }
  | .shiftv s sf d n m => do
      let w := width sf
      if d == 32 || n == 32 || m == 32 then none else
      let a ← rd w n
      let b ← rd w m
      let k := b.ext 0 (if sf then 6 else 5)
      let v : E := match s with
        | .lsl => (E.op2 .shl a k).trunc w
        | .lsr => E.op2 .shr a k
        | .asr => (E.op2 .sar (a.sext w) k).trunc w
        | .ror => (E.or (.op2 .shr a k) (.op2 .shl a (.sub (.nat w) k))).trunc w
      some { sets := ← wr w d v }
  | .madd sub sf d n m a => do
      let w := width sf
      if d == 32 || n == 32 || m == 32 || a == 32 then none else
      let p := E.op2 .mul (← rd w n) (← rd w m)
      let c ← rd w a
      some { sets := ← wr w d (if sub then .sub c p else .add c p) }
  | .maddl signed sub d n m a => do
      if d == 32 || n == 32 || m == 32 || a == 32 then none else
      let p := E.op2 (if signed then .mul32s else .mul32u) (← rd 32 n) (← rd 32 m)
      let c ← rd 64 a
      some { sets := ← wr 64 d (if sub then .sub c p else .add c p) }
  | .mulh signed d n m => do
      if d == 32 || n == 32 || m == 32 then none else
      some { sets := ← wr 64 d (.op2 (if signed then .smulh else .umulh) (← rd 64 n) (← rd 64 m)) }
  | .csel op sf d n m c => do
      let w := width sf
      if d == 32 || n == 32 || m == 32 then none else
      -- with both sources zero, cset and csetm: written as the "not" of the condition
      if n == 31 && m == 31 && op == .csinc then return { sets := ← wr w d (flagNot c.holds) }
      if n == 31 && m == 31 && op == .csinv then return { sets := ← wr w d (maskOf w (flagNot c.holds)) }
      let a ← rd w n
      let b ← rd w m
      let f : E := match op with
        | .csel => b | .csinc => (E.add b (.c 1)).trunc w | .csinv => (E.not b).trunc w | .csneg => (E.sub (.c 0) b).trunc w
      some { sets := ← wr w d (.mux c.holds a f) }
  | .ccmp neg sf n b nzcv c => do
      let w := width sf
      if n == 32 || 16 ≤ nzcv then none else
      match b with
      | .imm v => if 32 ≤ v.toNat then none else pure ()
      | .reg _ .lsl 0 => pure ()
      | _ => none
      let a ← rd w n
      let x ← src w b
      let v := if neg then E.add a x else E.sub a x
      let fl := if neg then addFlags w a x (.c 0) v else subFlags w a x (.c 0) v
      let imm := fun (k : Nat) => E.c (BitVec.ofNat 64 (nzcv / 2 ^ k % 2))
      let pick := fun (l : Loc) (k : Nat) => (l, E.mux c.holds ((fl.lookup l).getD (.c 0)) (imm k))
      some { sets := [pick nLoc 3, pick zLoc 2, pick cLoc 1, pick vLoc 0] }
  | .unary op sf d n => do
      let w := width sf
      if d == 32 || n == 32 then none else
      let a ← rd w n
      let v : E := match op with
        | .clz => if sf then .op1 .lzcnt a else .sub (.op1 .lzcnt a) (.nat 32)
        | .rbit => reverseBits w a
        | .rev => reverseBytes w (w / 8) a
        | .rev16 => reverseBytes w 2 a
        | .rev32 => reverseBytes w 4 a
      if op == .rev32 && !sf then none else
      some { sets := ← wr w d v }
  | .ld bytes signed sf t a => do
      if !(bytes == 1 || bytes == 2 || bytes == 4 || bytes == 8) || t == 32 then none else
      if bytes == 8 && (signed || !sf) then none else
      if signed && bytes == 4 && !sf then none else
      let v := if signed then ((E.m 0).sext (8 * bytes)).trunc (width sf) else E.m 0
      loadInto a bytes [(t, v)]
  | .st bytes t a => do
      if !(bytes == 1 || bytes == 2 || bytes == 4 || bytes == 8) || t == 32 then none else
      if a.writes && t == a.base && t != 31 then none else
      storeFrom a bytes [← rd (8 * bytes) t]
  | .ldpsw t1 t2 a => do
      if t1 == 32 || t2 == 32 || t1 == t2 then none else
      loadInto a 8 [(t1, ((E.m 0).ext 0 32).sext 32), (t2, ((E.m 0).ext 32 32).sext 32)]
  | .ldp bytes t1 t2 a => do
      if !(bytes == 4 || bytes == 8) || t1 == 32 || t2 == 32 || t1 == t2 then none else
      let (v1, v2) := if bytes == 8 then (E.m 0, E.m 1) else ((E.m 0).ext 0 32, (E.m 0).ext 32 32)
      loadInto a (2 * bytes) [(t1, v1), (t2, v2)]
  | .stp bytes t1 t2 a => do
      if !(bytes == 4 || bytes == 8) || t1 == 32 || t2 == 32 then none else
      if a.writes && (t1 == a.base || t2 == a.base) then none else
      let x ← rd (8 * bytes) t1
      let y ← rd (8 * bytes) t2
      storeFrom a (2 * bytes) (if bytes == 8 then [x, y] else [.or x (y.shl 32)])
  | .b => match ops with
      | [t] => do some { next := .jump (← t.target) }
      | _ => none
  | .bl => match ops with
      | [t] => do some { sets := [(xLoc 30, .next)], next := .jump (← t.target) }
      | _ => none
  | .br link n => if 31 ≤ n then none else some { sets := if link then [(xLoc 30, .next)] else [], next := .jump (.reg (xLoc n)) }
  | .ret => some { next := .jump (.reg (xLoc 30)) }
  | .bcond c => match ops with
      | [t] => do some { next := .branch c.holds (← t.target) }
      | _ => none
  | .cbz nz sf n => match ops with
      | [t] => do
          if n == 32 then none else
          let a ← rd (width sf) n
          some { next := .branch (if nz then flagNot (.op1 .eqz a) else .op1 .eqz a) (← t.target) }
      | _ => none
  | .tbz nz n bit => match ops with
      | [t] => do
          if n == 32 || 64 ≤ bit then none else
          let a ← rd 64 n
          some { next := .branch (if nz then a.ext bit 1 else flagNot (a.ext bit 1)) (← t.target) }
      | _ => none
  | .adr d => match ops with
      | [.mem m] => do
          if m.base.isSome || m.index.isSome || !(m.sym.isSome || m.rel) then none else
          some { sets := ← wr 64 d m.addr }
      | _ => none
  | .adrp d => match ops with
      | [.mem m] => do
          if m.base.isSome || m.index.isSome || !(m.sym.isSome || m.rel) || d == 32 then none else
          some { sets := ← wr 64 d (.and m.addr (.c (~~~0xfff))) }
      | _ => none
  | .udiv sf d n m => do
      if d == 32 || n == 32 || m == 32 then none else
      some { sets := ← wr (width sf) d (.op .div2 (.c 0) (← rd (width sf) n) (← rd (width sf) m)) }
  | .prfm a => do
      let (_, wb, _) ← a.eval
      if !wb.isEmpty then none else some {}
  | .mrs d r => do
      if d == 32 || d == 31 then none else
      let v : E := match r with
        | .nzcv => orAll [(E.reg nLoc).shl 31, (E.reg zLoc).shl 30, (E.reg cLoc).shl 29, (E.reg vLoc).shl 28]
        | .fpcr => .reg fpcrLoc
        | .fpsr => .reg fpsrLoc
        | .dit => (E.reg ditLoc).shl 24
      some { sets := ← wr 64 d v }
  | .msr r n => do
      if n == 32 then none else
      let a ← rd 64 n
      match r with
      | .nzcv => some { sets := [(nLoc, a.ext 31 1), (zLoc, a.ext 30 1), (cLoc, a.ext 29 1), (vLoc, a.ext 28 1)] }
      | .fpcr => some { sets := [(fpcrLoc, a)], require := [.op1 .eqz (.and a (.c (~~~0x07c00000)))] }
      -- bits 28 to 31 exist only on cores with AArch32
      | .fpsr => some { sets := [(fpsrLoc, .and a (.c 0x0800009f))], require := [.op1 .eqz (a.ext 28 4)] }
      | .dit => some { sets := [(ditLoc, a.ext 24 1)] }
  | .msrImm r v => match r with
      | .dit => if v < 2 then some { sets := [(ditLoc, .nat v)] } else none
      | _ => none
  -- vectors
  | .vldr bytes t a => do
      if !(bytes == 1 || bytes == 2 || bytes == 4 || bytes == 8 || bytes == 16) || 32 ≤ t then none else
      let (addr, wb, rq) ← a.eval
      some { acc := some { addr, size := bytes, load := true }, sets := wb ++ vset t (8 * bytes) (fun l => E.m l), require := rq }
  | .vstr bytes t a => do
      if !(bytes == 4 || bytes == 8 || bytes == 16) || 32 ≤ t then none else
      storeFrom a bytes (if bytes == 16 then [lane t 0, lane t 1] else [lane t 0])
  | .vldp bytes t1 t2 a => do
      if !(bytes == 8 || bytes == 16) || 32 ≤ t1 || 32 ≤ t2 || t1 == t2 then none else
      let (addr, wb, rq) ← a.eval
      let k := bytes / 8
      some { acc := some { addr, size := 2 * bytes, load := true },
             sets := wb ++ vset t1 (8 * bytes) (fun l => E.m l) ++ vset t2 (8 * bytes) (fun l => E.m (k + l)), require := rq }
  | .vstp bytes t1 t2 a => do
      if !(bytes == 8 || bytes == 16) || 32 ≤ t1 || 32 ≤ t2 then none else
      storeFrom a (2 * bytes) (if bytes == 16 then [lane t1 0, lane t1 1, lane t2 0, lane t2 1] else [lane t1 0, lane t2 0])
  | .ld1 r ts a => do
      if !r.ok || ts.isEmpty || 4 < ts.length || !(ts.all (· < 32)) || !(decide ts.Nodup) then none else
      if let .idx .. := a then none
      let (addr, wb, rq) ← a.eval
      let k := r.bits / 64
      some { acc := some { addr, size := ts.length * r.bits / 8, load := true },
             sets := wb ++ ts.zipIdx.flatMap (fun (t, i) => vset t r.bits (fun l => E.m (k * i + l))), require := rq }
  | .ldn r ts a => do
      if !r.ok || r.count == 1 || !structures ts a then none else
      let (addr, wb, rq) ← a.eval
      some { acc := some { addr, size := ts.length * r.bits / 8, load := true },
             sets := wb ++ ts.zipIdx.flatMap (fun (t, i) => vset t r.bits (pack r.esize fun j => loaded r.esize (ts.length * j + i))),
             require := rq }
  | .stn r ts a => do
      if !r.ok || r.count == 1 || !structures ts a then none else
      storeFrom a (ts.length * r.bits / 8)
        (wordsOfElements r.esize (ts.length * r.count) fun j => el (ts.getD (j % ts.length) 0) r.esize (j / ts.length))
  | .addhn r d n m =>
      if !(r.ok && d < 32 && n < 32 && m < 32) then none else
      narrow false r d fun j => (E.add (el n (2 * r.esize) j) (el m (2 * r.esize) j)).ext r.esize r.esize
  | .across op r d n => across op r d n
  | .st1 r ts a => do
      if !r.ok || ts.isEmpty || 4 < ts.length || !(ts.all (· < 32)) then none else
      if let .idx .. := a then none
      let k := r.bits / 64
      storeFrom a (ts.length * r.bits / 8) (ts.flatMap fun t => (List.range k).map (lane t))
  | .ld1r r t a => do
      if !r.ok || 32 ≤ t then none else
      if let .idx .. := a then none
      let (addr, wb, rq) ← a.eval
      some { acc := some { addr, size := r.esize / 8, load := true },
             sets := wb ++ vset t r.bits (pack r.esize fun _ => (E.m 0).trunc r.esize), require := rq }
  | .ld1El esize t i a => do
      if !(Arr.ok ⟨esize, 128 / esize⟩) || 32 ≤ t || 128 / esize ≤ i then none else
      if let .idx .. := a then none
      let (addr, wb, rq) ← a.eval
      some { acc := some { addr, size := esize / 8, load := true },
             sets := wb ++ vset t 128 (pack esize fun j => if j == i then (E.m 0).trunc esize else el t esize j), require := rq }
  | .st1El esize t i a => do
      if !(Arr.ok ⟨esize, 128 / esize⟩) || 32 ≤ t || 128 / esize ≤ i then none else
      if let .idx .. := a then none
      storeFrom a (esize / 8) [el t esize i]
  | .v3 op r d n m => if r.ok then vthree op r d n m else none
  | .v3el op r d n m i => if r.ok then vthreeEl op r d n m i else none
  | .vlong op upper r d n m => vlong op upper r d n m none
  | .vlongEl op upper r d n m i => vlong op upper r d n m (some i)
  | .vshift op upper r d n k => if r.ok then vshift op upper r d n k else none
  | .vunary op upper r d n => if r.ok then vunary op upper r d n else none
  | .movi q d pat => if 32 ≤ d then none else some { sets := vset d (if q then 128 else 64) fun _ => .c pat }
  | .dupEl r d n i => do
      if !r.ok || 32 ≤ d || 32 ≤ n || 128 / r.esize ≤ i then none else
      vwrite r d fun _ => el n r.esize i
  | .dupGen r d n => do
      if !r.ok || 32 ≤ d || n == 32 then none else
      let a ← rd (max 32 r.esize) n
      vwrite r d fun _ => a.trunc r.esize
  | .insEl esize d di n ni => do
      if !(Arr.ok ⟨esize, 128 / esize⟩) || 32 ≤ d || 32 ≤ n || 128 / esize ≤ di || 128 / esize ≤ ni then none else
      some { sets := vset d 128 (pack esize fun j => if j == di then el n esize ni else el d esize j) }
  | .insGen esize d di n => do
      if !(Arr.ok ⟨esize, 128 / esize⟩) || 32 ≤ d || 128 / esize ≤ di || n == 32 then none else
      let a ← rd (max 32 esize) n
      some { sets := vset d 128 (pack esize fun j => if j == di then a.trunc esize else el d esize j) }
  | .umov esize d n ni => do
      if !(Arr.ok ⟨esize, 128 / esize⟩) || 32 ≤ n || 128 / esize ≤ ni || d == 32 then none else
      some { sets := ← wr 64 d (el n esize ni) }
  | .fmovGen toV d n => do
      if toV then
        if 32 ≤ d || n == 32 then none else
        let a ← rd 64 n
        some { sets := vset d 64 fun _ => a }
      else
        if 32 ≤ n || d == 32 then none else
        some { sets := ← wr 64 d (lane n 0) }
  | .fmovW toV d n => do
      if toV then
        if 32 ≤ d || n == 32 then none else
        let a ← rd 32 n
        some { sets := vset d 64 fun _ => a }
      else
        if 32 ≤ n || d == 32 then none else
        some { sets := ← wr 32 d (lane n 0) }
  | .vext q d n m k => do
      if 32 ≤ d || 32 ≤ n || 32 ≤ m || (if q then 16 else 8) ≤ k then none else
      let nb := if q then 16 else 8
      let byte := fun (j : Nat) => if j + k < nb then el n 8 (j + k) else el m 8 (j + k - nb)
      some { sets := vset d (8 * nb) (pack 8 byte) }
  | .tbl tbx q d ts m => table tbx q d ts m
  | .ptrue .. | .pfalse _ | .plogic .. | .zload .. | .zldr .. | .zstr .. | .pldr .. | .pstr .. | .z3 .. | .zp .. | .zshift ..
  | .zlogicImm .. | .zsel .. | .zdupEl .. | .zdupImm .. | .zdupGen .. | .zmov .. | .zadr .. | .ztbl .. | .zext .. | .rdvl .. | .cntd ..
  | .zarithImm .. | .zdupQ .. | .zfmaEl .. | .zcadd .. | .zcmpImm .. | .zsplice .. | .ptrn .. =>
      zsem i ops
  | .vimm orr q d pat =>
      if 32 ≤ d then none else
      some { sets := vset d (if q then 128 else 64) fun l => if orr then .or (lane d l) (.c pat) else .and (lane d l) (.c (~~~pat)) }
  | .aes inv d n =>
      if 32 ≤ d || 32 ≤ n then none else
      some { sets := vset d 128 (pack 32 (E.aesColumn inv fun k => .xor (el d 8 k) (el n 8 k))) }
  | .aesmc inv d n => if 32 ≤ n then none else vwrite ⟨32, 4⟩ d fun j => .op1 (.mixColumn inv) (el n 32 j)
  | .pmull upper d n m =>
      if 32 ≤ n || 32 ≤ m then none else
      let h := if upper then 1 else 0
      vwrite ⟨64, 2⟩ d fun l => .op2 (if l == 0 then .clmulLo else .clmulHi) (lane n h) (lane m h)
  | .dot signed q d n m i =>
      if 32 ≤ n || 32 ≤ m || i.any (4 ≤ ·) then none else
      let byte := fun (v k : Nat) => if signed then (el v 8 k).sext 8 else el v 8 k
      vwrite ⟨32, if q then 4 else 2⟩ d fun j =>
        (List.range 4).foldl (fun acc t => acc.add (.op2 .mul (byte n (4 * j + t)) (byte m (4 * i.getD j + t)))) (el d 32 j)
  | .sha3 op d n m a k => do
      if 32 ≤ d || 32 ≤ n || 32 ≤ m || 32 ≤ a || 64 ≤ k then none else
      let f : Nat → E := fun l => match op with
        | .eor3 => .xor (lane n l) (.xor (lane m l) (lane a l))
        | .bcax => .xor (lane n l) (.and (lane m l) (E.not (lane a l)))
        | .xar => if k == 0 then .xor (lane n l) (lane m l) else .op2 .rol (.xor (lane n l) (lane m l)) (.nat (64 - k))
        | .rax1 => .xor (lane n l) (.op2 .rol (lane m l) (.nat 1))
      some { sets := vset d 128 f }
  | .sha512 op d n m => do
      if 32 ≤ d || 32 ≤ n || 32 ≤ m then none else
      let ror (x : E) (k : Nat) : E := .op2 .rol x (.nat (64 - k))
      let three (x y z : E) : E := .xor x (.xor y z)
      let step1 (e f g w : E) : E := ((E.xor (.and e f) (.and e.not g)).add (three (ror e 14) (ror e 18) (ror e 41))).add w
      let step0 (a b c w : E) : E := ((three (.and a b) (.and a c) (.and b c)).add (three (ror a 28) (ror a 34) (ror a 39))).add w
      let s0 (x : E) : E := three (ror x 1) (ror x 8) (x.shr 7)
      let s1 (x : E) : E := three (ror x 19) (ror x 61) (x.shr 6)
      let f : Nat → E := fun l => match op with
        | .h =>
          let hi := step1 (lane m 1) (lane n 0) (lane n 1) (lane d 1)
          if l == 1 then hi else step1 (hi.add (lane m 0)) (lane m 1) (lane n 0) (lane d 0)
        | .h2 =>
          let hi := step0 (lane m 0) (lane m 1) (lane n 0) (lane d 1)
          if l == 1 then hi else step0 hi (lane m 0) (lane m 1) (lane d 0)
        | .su0 => (lane d l).add (s0 (if l == 0 then lane d 1 else lane n 0))
        | .su1 => ((lane d l).add (s1 (lane n l))).add (lane m l)
      some { sets := vset d 128 f }

end Isa.A64
