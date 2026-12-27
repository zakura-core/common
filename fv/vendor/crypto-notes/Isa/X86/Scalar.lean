import Isa.Instr
/-!
# Meaning of the scalar instructions

Flags modelled: CF, ZF, SF, OF (as words 0 or 1).  PF, AF and DF are not modelled; no instruction of the subset
reads PF or AF, and `rep stosq`, which reads DF, is taken to run with DF clear, as the calling convention demands.  Forms that are not listed have no meaning (`none`): the
machine is stuck on them, so nothing can be proved of code that executes them.
-/
namespace Isa.X86
open Core

def rax : Loc := 0
def rcx : Loc := 1
def rdx : Loc := 2
def rsp : Loc := 4
def rbp : Loc := 5
def rdi : Loc := 7

def okWidth (w : Nat) : Bool := w == 64 || w == 32 || w == 16 || w == 8

/-- Width in bits of a register or memory operand. -/
def _root_.Isa.Core.Operand.width : Operand → Option Nat
  | .r n w => if n < 16 && okWidth w || n < 20 && w == 8 then some w else none
  | .mem m => if okWidth (8 * m.size) then some (8 * m.size) else none
  | _ => none

/-- Value of a source operand of width `w`, zero extended. -/
def _root_.Isa.Core.Operand.read (w : Nat) : Operand → Option E
  | .r n b =>
    if b != w then none
    else if n < 16 then some ((E.reg n).trunc w)
    else if n < 20 && w == 8 then some ((E.reg (n - 16)).ext 8 8) else none
  | .mem m => if 8 * m.size == w then some (.m 0) else none
  | .imm x => some (.c (W.ext x 0 w))
  | _ => none

/-- Writing the low `w` bits of `v` to a register: 32-bit writes clear the upper half, 16- and
8-bit writes keep the rest.  Numbers 16 to 19 are AH, CH, DH, BH. -/
def setReg (n w : Nat) (v : E) : Loc × E :=
  if 16 ≤ n then (n - 16, .or (.and (.reg (n - 16)) (.c (~~~0xff00))) ((v.trunc 8).shl 8))
  else if w < 32 then (n, .or (((E.reg n).shr w).shl w) (v.trunc w)) else (n, v.trunc w)

def _root_.Isa.Core.Operand.mem? : Operand → Option MemOp
  | .mem m => some m
  | _ => none

/-- The access of an instruction that only reads its memory operand, if it has one. -/
def loadOf : List Operand → Option Access
  | [] => none
  | .mem m :: _ => some { addr := m.addr, size := m.size, load := true }
  | _ :: r => loadOf r

/-- At most one memory operand. -/
def oneMem (ops : List Operand) : Bool := (ops.filter (·.mem?.isSome)).length ≤ 1

/-- An instruction that writes `v` to `dst` (`rmw`: which it also reads), reads `srcs` and sets flags. -/
def assign (dst : Operand) (rmw : Bool) (srcs : List Operand) (v : E)
    (flags : List (Loc × E) := []) (undef : List Loc := []) : Option Micro :=
  if !oneMem (dst :: srcs) then none else
  match dst with
  | .r n w => some { acc := loadOf srcs, sets := setReg n w v :: flags, undef }
  | .mem m => some { acc := some { addr := m.addr, size := m.size, load := rmw, store := [v] }, sets := flags, undef }
  | _ => none

/-- An instruction that sets flags only. -/
def flagsOnly (srcs : List Operand) (flags : List (Loc × E)) (undef : List Loc := []) : Option Micro :=
  if oneMem srcs then some { acc := loadOf srcs, sets := flags, undef } else none

/-- ZF and SF of a result of width `w`. -/
def zs (w : Nat) (v : E) : List (Loc × E) :=
  [(.zf, .op1 .eqz (v.trunc w)), (.sf, v.ext (w - 1) 1)]

def addFlags (w : Nat) (a b c v : E) : List (Loc × E) :=
  (.cf, .op (.carry w) a b c) :: (.of, .op (.ovfAdd w) a b c) :: zs w v

def subFlags (w : Nat) (a b c v : E) : List (Loc × E) :=
  (.cf, .op (.borrow w) a b c) :: (.of, .op (.ovfSub w) a b c) :: zs w v

def logicFlags (w : Nat) (v : E) : List (Loc × E) := (.cf, .c 0) :: (.of, .c 0) :: zs w v

def flagNot (e : E) : E := .op1 .eqz e

/-- A word that is non-zero exactly if the condition holds; 0 or 1 if the flags are. -/
def CC.holds : CC → E
  | .o => .reg .of
  | .no => flagNot (.reg .of)
  | .b => .reg .cf
  | .ae => flagNot (.reg .cf)
  | .e => .reg .zf
  | .ne => flagNot (.reg .zf)
  | .be => .or (.reg .cf) (.reg .zf)
  | .a => flagNot (.or (.reg .cf) (.reg .zf))
  | .s => .reg .sf
  | .ns => flagNot (.reg .sf)
  | .l => .xor (.reg .sf) (.reg .of)
  | .ge => flagNot (.xor (.reg .sf) (.reg .of))
  | .le => .or (.reg .zf) (.xor (.reg .sf) (.reg .of))
  | .g => flagNot (.or (.reg .zf) (.xor (.reg .sf) (.reg .of)))

/-- Two operands `d, s` of one width; `f w a b` gives the result and the flags. -/
def binary (d s : Operand) (write : Bool) (f : Nat → E → E → E × List (Loc × E)) : Option Micro := do
  let w ← d.width
  let a ← d.read w
  let b ← s.read w
  let r := f w a b
  if write then assign d true [s] r.1 r.2 else flagsOnly [d, s] r.2

/-- One operand. -/
def unary (d : Operand) (f : Nat → E → E × List (Loc × E)) : Option Micro := do
  let w ← d.width
  let a ← d.read w
  let r := f w a
  assign d true [] r.1 r.2

/-- `d := f a b` for a register `d` of 32 or 64 bits that is not read. -/
def ternary (d s t : Operand) (f : Nat → E → E → E × List (Loc × E)) (undef : List Loc := []) : Option Micro :=
  match d with
  | .r _ w => if w < 32 then none else do
    let a ← s.read w
    let b ← t.read w
    let r := f w a b
    assign d false [s, t] r.1 r.2 undef
  | _ => none

/-- Mask of shift counts. -/
def countBits (w : Nat) : Nat := if w == 64 then 6 else 5

inductive Shift where
  | shl | shr | sar | rol | ror

/-- Result of a shift of the `w`-bit word `a` by `0 < n < w` bit positions. -/
def Shift.value (k : Shift) (w : Nat) (a : E) (n : Nat) : E :=
  match k with
  | .shl => a.shl n
  | .shr => a.shr n
  | .sar => .op2 .sar (a.sext w) (.nat n)
  | .rol => .or (a.shl n) (a.shr (w - n))
  | .ror => .or (a.shr n) (a.shl (w - n))

/-- Shifts and rotations by a constant.  OF is defined for a count of 1 only; a count of 0
changes nothing (modelled for 64-bit registers only). -/
def shiftImm (k : Shift) (d : Operand) (cnt : W) : Option Micro := do
  let w ← d.width
  let a ← d.read w
  let n := cnt.toNat % 2 ^ countBits w
  if n == 0 && w == 64 && d.mem?.isNone then some {} else
  if n == 0 || w ≤ n then none else
  let v := k.value w a n
  let top := v.ext (w - 1) 1
  let cf : E := match k with
    | .shl | .rol => a.ext (w - n) 1
    | .shr | .sar | .ror => a.ext (n - 1) 1
  let of : E := match k with
    | .shl | .rol => .xor top cf
    | .shr => a.ext (w - 1) 1
    | .sar => .c 0
    | .ror => .xor top (v.ext (w - 2) 1)
  let fl := match k with
    | .rol | .ror => [(Loc.cf, cf)]
    | _ => (Loc.cf, cf) :: zs w v
  if n == 1 then assign d true [] v ((Loc.of, of) :: fl) else assign d true [] v fl [.of]

/-- Result of a shift of a 32- or 64-bit word by a variable count. -/
def Shift.varValue (k : Shift) (w : Nat) (a cnt : E) : Option E :=
  let n := cnt.ext 0 (countBits w)
  match k with
  | .shl => some (.op2 .shl a n)
  | .shr => some (.op2 .shr a n)
  | .sar => some (.op2 .sar (a.sext w) n)
  | .rol => if w == 64 then some (.op2 .rol a n) else none
  | .ror => if w == 64 then some (.op2 .rol a (.sub (.c 0) n)) else none

/-- Shifts by CL.  The flags are left unspecified (the processor specifies some of them). -/
def shiftCl (k : Shift) (d : Operand) : Option Micro := do
  let w ← d.width
  if w < 32 then none else
  let a ← d.read w
  let v ← k.varValue w a (.reg rcx)
  assign d true [] v [] [.cf, .zf, .sf, .of]

def shift (k : Shift) : List Operand → Option Micro
  | [d] => shiftImm k d 1
  | [d, .imm c] => shiftImm k d c
  | [d, .r 1 8] => shiftCl k d
  | _ => none

/-- shld and shrd by a constant. -/
def doubleShift (left : Bool) (d s : Operand) (cnt : W) : Option Micro := do
  let w ← d.width
  if w < 32 || s.mem?.isSome then none else
  let a ← d.read w
  let b ← s.read w
  let n := cnt.toNat % w
  if n == 0 then none else
  let v : E := if left then .or (a.shl n) (b.shr (w - n)) else .or (a.shr n) (b.shl (w - n))
  let cf := if left then a.ext (w - n) 1 else a.ext (n - 1) 1
  assign d true [] v ((.cf, cf) :: zs w v) [.of]

/-- 64-bit shld and shrd by CL; the flags are left unspecified. -/
def doubleShiftCl (left : Bool) (d s : Operand) : Option Micro := do
  if s.mem?.isSome then none else
  let a ← d.read 64
  let b ← s.read 64
  let n := (E.reg rcx).ext 0 6
  let k := E.sub (.c 64) n
  let v : E := if left then .or (.op2 .shl a n) (.op2 .shr b k) else .or (.op2 .shr a n) (.op2 .shl b k)
  assign d true [] v [] [.cf, .zf, .sf, .of]

/-- The `n` low bytes of `a` in reverse order. -/
def swapBytes (a : E) : Nat → Nat → E
  | 0, _ => .c 0
  | k + 1, n => .or ((a.ext (8 * k) 8).shl (8 * (n - 1 - k))) (swapBytes a k n)

/-- CF and OF of a signed product of `w`-bit words: set if it does not fit. -/
def imulOverflow (w : Nat) (a b : E) : E :=
  if w == 64 then flagNot (.op1 .eqz (.xor (.op2 .smulh a b) (.op2 .sar (.op2 .mul a b) (.nat 63))))
  else
    let p := E.op2 .mul (a.sext w) (b.sext w)
    flagNot (.op1 .eqz (.xor p (p.sext w)))

def imulTo (d s t : Operand) : Option Micro := do
  let w ← d.width
  if w < 16 || d.mem?.isSome then none else
  let a ← s.read w
  let b ← t.read w
  let o := imulOverflow w a b
  assign d false [s, t] (.op2 .mul a b) [(.cf, o), (.of, o)] [.zf, .sf]

def jumpTarget : Operand → Option E
  | .r n 64 => if n < 16 then some (.reg n) else none
  | t => t.target

def pushWord (v : E) (next : Next) : Micro :=
  let a := E.sub (.reg rsp) (.c 8)
  { acc := some { addr := a, size := 8, store := [v] }, sets := [(rsp, a)], next }

/-- bt, bts, btr, btc: on a register, or on memory with a constant index. -/
def bitTest (d s : Operand) (f : Option (E → E → E)) : Option Micro := do
  let w ← d.width
  if w < 32 || s.mem?.isSome || (d.mem?.isSome && s.width.isSome) then none else
  let a ← d.read w
  let b ← s.read w
  let n := b.ext 0 (countBits w)
  let fl := [(Loc.cf, (E.op2 .shr a n).ext 0 1)]
  match f with
  | none => flagsOnly [d] fl [.of, .sf, .zf]
  | some f => assign d true [] (f a (.op2 .shl (.c 1) n)) fl [.of, .sf, .zf]

def semS (m : SMn) (ops : List Operand) : Option Micro :=
  match m, ops with
  | .nop, _ | .lfence, _ | .fwait, _ => some {}
  | .ud, _ => none
  | .mov, [d, s] => do
      let w ← d.width
      assign d false [s] (← s.read w)
  | .movzx, [.r n w, s] => do
      let u ← s.width
      if w ≤ u || 16 < u then none else assign (.r n w) false [s] (← s.read u)
  | .movsx, [.r n w, s] => do
      let u ← s.width
      if w ≤ u then none else assign (.r n w) false [s] ((← s.read u).sext u)
  | .movbe, [d, s] => do
      let w ← d.width
      if w < 16 || d.mem?.isSome == s.mem?.isSome then none else
      assign d false [s] (swapBytes (← s.read w) (w / 8) (w / 8))
  | .lea, [.r n w, .mem m] => if w < 32 then none else assign (.r n w) false [] m.addr
  | .xchg, [.r 0 16, .r 0 16] => some {}
  | .xchg, [.r n w, .r k u] =>
      if w != u || w < 32 || 16 ≤ n || 16 ≤ k || (n == 0 && k == 0) then none else
      some { sets := [setReg n w (.reg k), setReg k w (.reg n)] }
  | .bswap, [.r n w] => if w < 32 then none else unary (.r n w) fun w a => (swapBytes a (w / 8) (w / 8), [])
  | .cqo, [] => some { sets := [(rdx, .op2 .sar (.reg rax) (.nat 63))] }
  | .cdq, [] => some { sets := [setReg rdx 32 (.op2 .sar ((E.reg rax).sext 32) (.nat 63))] }
  | .add, [d, s] => binary d s true fun w a b => let v := E.add a b; (v, addFlags w a b (.c 0) v)
  | .adc, [d, s] => binary d s true fun w a b =>
      let v := E.op .adc a b (.reg .cf); (v, addFlags w a b (.reg .cf) v)
  | .sub, [d, s] => binary d s true fun w a b => let v := E.sub a b; (v, subFlags w a b (.c 0) v)
  | .sbb, [d, s] => binary d s true fun w a b =>
      let v := E.op .sbb a b (.reg .cf); (v, subFlags w a b (.reg .cf) v)
  | .cmp, [d, s] => binary d s false fun w a b => let v := E.sub a b; (v, subFlags w a b (.c 0) v)
  | .neg, [d] => unary d fun w a => let v := E.sub (.c 0) a; (v, subFlags w (.c 0) a (.c 0) v)
  | .inc, [d] => unary d fun w a =>
      let v := E.add a (.c 1); (v, (.of, .op (.ovfAdd w) a (.c 1) (.c 0)) :: zs w v)
  | .dec, [d] => unary d fun w a =>
      let v := E.sub a (.c 1); (v, (.of, .op (.ovfSub w) a (.c 1) (.c 0)) :: zs w v)
  | .adcx, [.r n w, s] => if w < 32 || s.width.isNone then none else binary (.r n w) s true fun w a b =>
      (.op .adc a b (.reg .cf), [(.cf, .op (.carry w) a b (.reg .cf))])
  | .adox, [.r n w, s] => if w < 32 || s.width.isNone then none else binary (.r n w) s true fun w a b =>
      (.op .adc a b (.reg .of), [(.of, .op (.carry w) a b (.reg .of))])
  | .and, [d, s] => binary d s true fun w a b => let v := E.and a b; (v, logicFlags w v)
  | .or, [d, s] => binary d s true fun w a b => let v := E.or a b; (v, logicFlags w v)
  | .xor, [d, s] => binary d s true fun w a b => let v := E.xor a b; (v, logicFlags w v)
  | .test, [d, s] => binary d s false fun w a b => let v := E.and a b; (v, logicFlags w v)
  | .not, [d] => unary d fun _ a => (a.not, [])
  | .andn, [d, .r n u, t] => ternary d (.r n u) t fun w a b => let v := E.and a.not b; (v, logicFlags w v)
  | .mul, [s] => do
      let w ← s.width
      if w != 64 then none else
      let b ← s.read 64
      let hi := E.op2 .umulh (.reg rax) b
      let o := flagNot (.op1 .eqz hi)
      some { acc := loadOf [s], sets := [(rax, .op2 .mul (.reg rax) b), (rdx, hi), (.cf, o), (.of, o)],
             undef := [.zf, .sf] }
  | .imul, [s] => do
      let w ← s.width
      if w != 64 then none else
      let b ← s.read 64
      let o := imulOverflow 64 (.reg rax) b
      some { acc := loadOf [s],
             sets := [(rax, .op2 .mul (.reg rax) b), (rdx, .op2 .smulh (.reg rax) b), (.cf, o), (.of, o)],
             undef := [.zf, .sf] }
  | .imul, [d, s] => if s.width.isNone then none else imulTo d d s
  | .imul, [d, s, .imm c] => if s.width.isNone then none else imulTo d s (.imm c)
  | .mulx, [.r h 64, .r l 64, s] => do
      if 16 ≤ h || 16 ≤ l || s.width.isNone then none else
      let b ← s.read 64
      some { acc := loadOf [s], sets := [(l, .op2 .mul (.reg rdx) b), (h, .op2 .umulh (.reg rdx) b)] }
  | .div, [s] => do
      -- rdx:rax or edx:eax by the operand; it faults unless the quotient fits
      let w ← s.width
      if w < 32 then none else
      let b ← s.read w
      let high := (E.reg rdx).trunc w
      let f := fun o => if w == 64 then E.op o high (.reg rax) b else .op o (.c 0) ((high.shl 32).or ((E.reg rax).trunc 32)) b
      some { acc := loadOf [s], sets := [(rax, f .div2), (rdx, f .rem2)], undef := [.cf, .zf, .sf, .of], require := [.op2 .ltu high b] }
  | .shl, ops => shift .shl ops
  | .shr, ops => shift .shr ops
  | .sar, ops => shift .sar ops
  | .rol, ops => shift .rol ops
  | .ror, ops => shift .ror ops
  | .rcl, [d, .imm 1] => unary d fun w a =>
      (.or (a.shl 1) ((E.reg .cf).ext 0 1), [(.cf, a.ext (w - 1) 1), (.of, .xor (a.ext (w - 1) 1) (a.ext (w - 2) 1))])
  | .rcr, [d, .imm 1] => unary d fun w a =>
      let c := (E.reg .cf).ext 0 1
      (.or (a.shr 1) (c.shl (w - 1)), [(.cf, a.ext 0 1), (.of, .xor (a.ext (w - 1) 1) c)])
  | .shld, [d, s, .imm c] => doubleShift true d s c
  | .shrd, [d, s, .imm c] => doubleShift false d s c
  | .shld, [d, s, .r 1 8] => doubleShiftCl true d s
  | .shrd, [d, s, .r 1 8] => doubleShiftCl false d s
  | .shlx, [d, s, .r n u] => ternary d s (.r n u) fun w a b => (.op2 .shl a (b.ext 0 (countBits w)), [])
  | .shrx, [d, s, .r n u] => ternary d s (.r n u) fun w a b => (.op2 .shr a (b.ext 0 (countBits w)), [])
  | .sarx, [d, s, .r n u] => ternary d s (.r n u) fun w a b => (.op2 .sar (a.sext w) (b.ext 0 (countBits w)), [])
  | .rorx, [d, s, .imm c] => ternary d s (.imm c) fun w a _ =>
      let n := c.toNat % w
      (if n == 0 then a else Shift.ror.value w a n, [])
  | .bzhi, [d, s, .r n u] => ternary d s (.r n u) fun w a b =>
      let k := b.ext 0 8
      -- a shift by 64 or more gives 0, so the mask is then all ones
      let v := E.and a (.sub (.op2 .shl (.c 1) k) (.c 1))
      (v, (.cf, .op2 .ltu (.nat (w - 1)) k) :: (.of, .c 0) :: zs w v)
  | .blsi, [d, s] => ternary d s (.imm 0) fun w a _ =>
      let v := E.and a (.sub (.c 0) a); (v, (.cf, flagNot (.op1 .eqz a)) :: (.of, .c 0) :: zs w v)
  | .blsr, [d, s] => ternary d s (.imm 0) fun w a _ =>
      let v := E.and a (.sub a (.c 1)); (v, (.cf, .op1 .eqz a) :: (.of, .c 0) :: zs w v)
  | .blsmsk, [d, s] => ternary d s (.imm 0) fun w a _ =>
      let v := E.xor a (.sub a (.c 1)); (v, (.cf, .op1 .eqz a) :: (.of, .c 0) :: zs w v)
  | .pdep, [d, .r n u, t] => ternary d (.r n u) t fun _ a b => (.op2 .pdep a b, [])
  | .pext, [d, .r n u, t] => ternary d (.r n u) t fun _ a b => (.op2 .pext a b, [])
  | .lzcnt, [d, s] => ternary d s (.imm 0) (undef := [.sf, .of]) fun w a _ =>
      let v := if w == 64 then E.op1 .lzcnt a else .sub (.op1 .lzcnt a) (.nat (64 - w))
      (v, [(.cf, .op1 .eqz a), (.zf, .op1 .eqz v)])
  | .tzcnt, [d, s] => ternary d s (.imm 0) (undef := [.sf, .of]) fun w a _ =>
      let v := E.op1 .tzcnt (if w == 64 then a else .or a (.nat (2 ^ w)))
      (v, [(.cf, .op1 .eqz a), (.zf, .op1 .eqz v)])
  | .popcnt, [d, s] => ternary d s (.imm 0) fun _ a _ =>
      (.op1 .popcnt a, [(.cf, .c 0), (.of, .c 0), (.sf, .c 0), (.zf, .op1 .eqz a)])
  | .bt, [d, s] => bitTest d s none
  | .bts, [d, s] => bitTest d s (some .or)
  | .btr, [d, s] => bitTest d s (some fun a b => .and a b.not)
  | .btc, [d, s] => bitTest d s (some .xor)
  | .clc, [] => some { sets := [(.cf, .c 0)] }
  | .stc, [] => some { sets := [(.cf, .c 1)] }
  | .cmc, [] => some { sets := [(.cf, flagNot (.reg .cf))] }
  | .repStosq, [self] => do
      -- one word a step, upwards (the direction flag is taken to be clear); a count of 0 is not modelled
      let left := E.sub (.reg rcx) (.c 1)
      some { acc := some { addr := .reg rdi, size := 8, store := [.reg rax] },
             sets := [(rdi, .add (.reg rdi) (.c 8)), (rcx, left)],
             require := [.reg rcx], next := .branch left (← self.target) }
  | .push, [.r n 64] => if n < 16 then some (pushWord (.reg n) .fall) else none
  | .push, [.imm c] => some (pushWord (.c c) .fall)
  | .pop, [.r n 64] => if 16 ≤ n then none else
      some { acc := some { addr := .reg rsp, size := 8, load := true },
             sets := [(rsp, .add (.reg rsp) (.c 8)), (n, .m 0)] }
  | .leave, [] =>
      some { acc := some { addr := .reg rbp, size := 8, load := true },
             sets := [(rsp, .add (.reg rbp) (.c 8)), (rbp, .m 0)] }
  | .call, [t] => do some (pushWord .next (.jump (← jumpTarget t)))
  | .ret, [] =>
      some { acc := some { addr := .reg rsp, size := 8, load := true },
             sets := [(rsp, .add (.reg rsp) (.c 8))], next := .jump (.m 0) }
  | .jmp, [t] => do some { next := .jump (← jumpTarget t) }
  | .jcc c, [t] => do some { next := .branch c.holds (← t.target) }
  | .cmov c, [.r n w, s] => if w < 16 || s.width.isNone then none else
      binary (.r n w) s true fun _ a b => (.mux c.holds b a, [])
  | .set c, [d] => do
      if (← d.width) != 8 then none else assign d false [] c.holds
  | _, _ => none

end Isa.X86
