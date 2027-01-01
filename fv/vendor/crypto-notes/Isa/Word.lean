/-!
# Words and pure word operations

Everything the machine model computes is built from the operations `Op` on 64-bit words.
This file is part of the trusted model.
-/
namespace Isa

abbrev W := BitVec 64

def W.ofBool (b : Bool) : W := if b then 1 else 0

/-- Bits `lo .. lo+len-1` of `x`, moved to the bottom. -/
def W.ext (x : W) (lo len : Nat) : W := BitVec.ofNat 64 ((x.toNat >>> lo) % 2 ^ len)

/-- The low `w` bits of `x` read as a signed integer. -/
def W.sval (x : W) (w : Nat) : Int :=
  let v := x.toNat % 2 ^ w
  if 2 * v < 2 ^ w then (v : Int) else (v : Int) - (2 ^ w : Nat)

def pdepAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, m => if m % 2 = 1 then x % 2 + 2 * pdepAux n (x / 2) (m / 2) else 2 * pdepAux n x (m / 2)

def pextAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, m => if m % 2 = 1 then x % 2 + 2 * pextAux n (x / 2) (m / 2) else pextAux n (x / 2) (m / 2)

def popAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + popAux n (x / 2)

def tzAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 1 then 0 else 1 + tzAux n (x / 2)

/-- The product of polynomials over GF(2), written as numbers; y has at most n bits. -/
def clmulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (if y % 2 = 1 then x else 0) ^^^ 2 * clmulAux n x (y / 2)

/-! ## Bytes as the field GF(2)[x] / (x^8 + x^4 + x^3 + x + 1) of AES -/
namespace GF8

def xtime (a : Nat) : Nat := if a < 128 then 2 * a else 2 * a ^^^ 0x11b

def mulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ mulAux n (xtime a) (b / 2)

def mul (a b : Nat) : Nat := mulAux 8 a b

/-- a^254, the inverse of a (0 for 0): six times square and multiply, then square. -/
def inv (a : Nat) : Nat := let p := Nat.repeat (fun p => mul (mul p p) a) 6 a; mul p p

def rotl (a k : Nat) : Nat := (a <<< k ||| a >>> (8 - k)) % 256

def sbox (a : Nat) : Nat := let b := inv a; b ^^^ rotl b 1 ^^^ rotl b 2 ^^^ rotl b 3 ^^^ rotl b 4 ^^^ 0x63

def sboxInv (a : Nat) : Nat := inv (rotl a 1 ^^^ rotl a 3 ^^^ rotl a 6 ^^^ 5)

/-- A column of four bytes times the circulant matrix with the first row p q r s. -/
def mix (p q r s x : Nat) : Nat :=
  let b := fun k => x >>> (8 * (k % 4)) % 256
  let row := fun k => (mul p (b k) ^^^ mul q (b (k + 1)) ^^^ mul r (b (k + 2)) ^^^ mul s (b (k + 3))) <<< (8 * k)
  row 0 ||| row 1 ||| row 2 ||| row 3

end GF8

/-! ## Double-precision floating point (IEEE 754 binary64, round to nearest even, subnormals kept) -/
namespace F64

def neg (x : W) : Bool := x.toNat.testBit 63
def expo (x : W) : Nat := (x.toNat >>> 52) % 2048
def frac (x : W) : Nat := x.toNat % 2 ^ 52
def isNaN (x : W) : Bool := expo x == 2047 && frac x != 0
def isInf (x : W) : Bool := expo x == 2047 && frac x == 0
def quiet (x : W) : W := x ||| 0x0008000000000000
def defaultNaN : W := 0xfff8000000000000
def signed (s : Bool) (bits : Nat) : W := BitVec.ofNat 64 (if s then 2 ^ 63 + bits else bits)

/-- Magnitude of a finite double in units of 2^-1074. -/
def mag (x : W) : Nat := if expo x = 0 then frac x else (2 ^ 52 + frac x) <<< (expo x - 1)

/-- Value of a finite double in units of 2^-1074. -/
def val (x : W) : Int := if neg x then -(mag x : Int) else mag x

/-- `n / 2^s` rounded to the nearest integer, ties to even. -/
def rne (n s : Nat) : Nat :=
  let q := n >>> s
  let r := n % 2 ^ s
  if 2 ^ s < 2 * r ∨ (2 * r = 2 ^ s ∧ q % 2 = 1) then q + 1 else q

/-- The double nearest to `v * 2^-(1074 + t)`; an exact zero has the sign `z`. -/
def round (z : Bool) (v : Int) (t : Nat) : W :=
  if v = 0 then signed z 0 else
  let n := v.natAbs
  let s := max (n.log2 + 1 - 53) t
  let bits := (s - t) * 2 ^ 52 + rne n s
  signed (v < 0) (min bits (2047 * 2 ^ 52))

/-- `±(a * b) ± c` with one rounding; `np` negates the product, `nc` the addend. -/
def fma (np nc : Bool) (a b c : W) : W :=
  let sp := (neg a ^^ neg b) ^^ np
  let sc := neg c ^^ nc
  if isNaN a then quiet a else if isNaN b then quiet b else if isNaN c then quiet c
  else if isInf a || isInf b then
    if (!isInf a && mag a == 0) || (!isInf b && mag b == 0) || (isInf c && sp != sc) then defaultNaN
    else signed sp (2047 * 2 ^ 52)
  else if isInf c then signed sc (2047 * 2 ^ 52)
  else
    let p : Int := if np then -(val a * val b) else val a * val b
    let q : Int := if nc then -(val c) else val c
    round (sp && sc) (p + q * 2 ^ 1074) 1074

/-- `a` minus the multiple of `2^-m` nearest to it (vreducepd, to nearest). -/
def reduce (m : Nat) (a : W) : W :=
  if isNaN a then quiet a else if isInf a then 0 else
  let r : Int := (mag a : Int) - (rne (mag a) (1074 - m) * 2 ^ (1074 - m) : Nat)
  round false (if neg a then -r else r) 0

/-- Zero or normal. -/
def plain (x : W) : Bool := expo x != 2047 && (expo x != 0 || frac x == 0)

/-- Operands and result are zero or normal, and a zero result is exact: no slow path of the processor. -/
def fmaOk (np nc : Bool) (a b c : W) : Bool :=
  plain a && plain b && plain c && plain (fma np nc a b c) &&
    (expo (fma np nc a b c) != 0 ||
      (if np then -(val a * val b) else val a * val b) + (if nc then -(val c) else val c) * 2 ^ 1074 == 0)

def reduceOk (m : Nat) (a : W) : Bool := plain a && plain (reduce m a)

/-- The double nearest to the signed word `a` (vcvtqq2pd, to nearest). -/
def ofInt (a : W) : W := round false (a.toInt * 2 ^ 1074) 0

/-- `a` rounded to the nearest integer, ties to even, as a signed number (meaningful for finite `a`). -/
def nearest (a : W) : Int := if neg a then -((rne (mag a) 1074 : Nat) : Int) else (rne (mag a) 1074 : Nat)

/-- The signed word nearest to `a` (vcvtpd2qq, to nearest); the processor's "integer indefinite" 2^63 if `a` is not a
number or that integer does not fit. -/
def toInt (a : W) : W :=
  if isNaN a || isInf a || decide (nearest a < -2 ^ 63) || decide (2 ^ 63 ≤ nearest a) then 0x8000000000000000
  else BitVec.ofInt 64 (nearest a)

/-- The operand is zero or normal and its integer fits: no exception and no slow path. -/
def toIntOk (a : W) : Bool := plain a && decide (-2 ^ 63 ≤ nearest a) && decide (nearest a < 2 ^ 63)

end F64

/-- Pure operations of up to three words (unused arguments are ignored). -/
inductive Op where
  | add | sub | mul | umulh | smulh
  | adc | sbb                      -- a + b + (c mod 2), a - b - (c mod 2)
  | carry (w : Nat)                -- carry out of bit w of a + b + c on w-bit words
  | borrow (w : Nat)               -- borrow of a - b - c on w-bit words
  | ovfAdd (w : Nat) | ovfSub (w : Nat)  -- signed overflow of the same
  | and | or | xor
  | tern (imm : Nat)               -- vpternlog: bit = imm[4a+2b+c]
  | shl | shr | sar                -- by b bit positions; b >= 64 shifts everything out
  | rol                            -- by b mod 64 bit positions
  | ext (lo len : Nat)             -- bits lo .. lo+len-1 of a
  | sext (w : Nat)                 -- low w bits of a, sign extended
  | eqz                            -- 1 if a = 0
  | ltu | lts                      -- 1 if a < b (unsigned, signed)
  | mux                            -- if a ≠ 0 then b else c
  | mul52lo | mul52hi              -- halves of the product of the low 52 bits
  | mul32u | mul32s                -- product of the low 32 bits (unsigned, signed)
  | pdep | pext                    -- a through the mask b
  | lzcnt | tzcnt | popcnt
  | fma (np nc : Bool)             -- doubles: ±(a * b) ± c
  | freduce (m : Nat)              -- doubles: a minus the nearest multiple of 2^-m
  | fmaOk (np nc : Bool) | freduceOk (m : Nat)   -- 1 if only zeros and normal doubles occur
  | cvtI2F | cvtF2I                -- doubles: from and to signed words, to nearest
  | cvtF2IOk                       -- 1 if the operand is zero or normal and its integer fits
  | div2 | rem2                    -- quotient (mod 2^64; 0 for c = 0) and remainder of a 2^64 + b by c
  | clmulLo | clmulHi              -- halves of the product without carries
  | sbox (inv : Bool)              -- AES: SubBytes of the low byte, or its inverse
  | mixColumn (inv : Bool)         -- AES: MixColumns of the low four bytes, or its inverse
  deriving DecidableEq, Repr, Inhabited

def ternBit (imm k : Nat) (m : W) : W := if imm.testBit k then m else 0

def Op.eval : Op → W → W → W → W
  | .add, a, b, _ => a + b
  | .sub, a, b, _ => a - b
  | .mul, a, b, _ => a * b
  | .umulh, a, b, _ => BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
  | .smulh, a, b, _ => BitVec.ofInt 64 ((a.toInt * b.toInt) / 2 ^ 64)
  | .adc, a, b, c => a + b + (c &&& 1)
  | .sbb, a, b, c => a - b - (c &&& 1)
  | .carry w, a, b, c => W.ofBool (2 ^ w ≤ a.toNat % 2 ^ w + b.toNat % 2 ^ w + c.toNat % 2)
  | .borrow w, a, b, c => W.ofBool (a.toNat % 2 ^ w < b.toNat % 2 ^ w + c.toNat % 2)
  | .ovfAdd w, a, b, c =>
      let s := a.sval w + b.sval w + (c.toNat % 2 : Nat)
      W.ofBool (2 * s < -(2 ^ w : Nat) || (2 ^ w : Nat) ≤ 2 * s)
  | .ovfSub w, a, b, c =>
      let s := a.sval w - b.sval w - (c.toNat % 2 : Nat)
      W.ofBool (2 * s < -(2 ^ w : Nat) || (2 ^ w : Nat) ≤ 2 * s)
  | .and, a, b, _ => a &&& b
  | .or, a, b, _ => a ||| b
  | .xor, a, b, _ => a ^^^ b
  | .tern i, a, b, c =>
      ternBit i 0 (~~~a &&& ~~~b &&& ~~~c) ||| ternBit i 1 (~~~a &&& ~~~b &&& c) |||
      ternBit i 2 (~~~a &&& b &&& ~~~c) ||| ternBit i 3 (~~~a &&& b &&& c) |||
      ternBit i 4 (a &&& ~~~b &&& ~~~c) ||| ternBit i 5 (a &&& ~~~b &&& c) |||
      ternBit i 6 (a &&& b &&& ~~~c) ||| ternBit i 7 (a &&& b &&& c)
  | .shl, a, b, _ => if b.toNat < 64 then a <<< b.toNat else 0
  | .shr, a, b, _ => if b.toNat < 64 then a >>> b.toNat else 0
  | .sar, a, b, _ => a.sshiftRight (min b.toNat 63)
  | .rol, a, b, _ => a.rotateLeft (b.toNat % 64)
  | .ext lo len, a, _, _ => a.ext lo len
  | .sext w, a, _, _ => BitVec.ofInt 64 (a.sval w)
  | .eqz, a, _, _ => W.ofBool (a = 0)
  | .ltu, a, b, _ => W.ofBool (a.toNat < b.toNat)
  | .lts, a, b, _ => W.ofBool (a.toInt < b.toInt)
  | .mux, a, b, c => if a = 0 then c else b
  | .mul52lo, a, b, _ => BitVec.ofNat 64 ((a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52)) % 2 ^ 52)
  | .mul52hi, a, b, _ => BitVec.ofNat 64 ((a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52)) >>> 52)
  | .mul32u, a, b, _ => BitVec.ofNat 64 (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32))
  | .mul32s, a, b, _ => BitVec.ofInt 64 (a.sval 32 * b.sval 32)
  | .pdep, a, b, _ => BitVec.ofNat 64 (pdepAux 64 a.toNat b.toNat)
  | .pext, a, b, _ => BitVec.ofNat 64 (pextAux 64 a.toNat b.toNat)
  | .lzcnt, a, _, _ => BitVec.ofNat 64 (if a = 0 then 64 else 63 - a.toNat.log2)
  | .tzcnt, a, _, _ => BitVec.ofNat 64 (tzAux 64 a.toNat)
  | .popcnt, a, _, _ => BitVec.ofNat 64 (popAux 64 a.toNat)
  | .fma np nc, a, b, c => F64.fma np nc a b c
  | .freduce m, a, _, _ => F64.reduce m a
  | .fmaOk np nc, a, b, c => W.ofBool (F64.fmaOk np nc a b c)
  | .freduceOk m, a, _, _ => W.ofBool (F64.reduceOk m a)
  | .cvtI2F, a, _, _ => F64.ofInt a
  | .cvtF2I, a, _, _ => F64.toInt a
  | .cvtF2IOk, a, _, _ => W.ofBool (F64.toIntOk a)
  | .div2, a, b, c => BitVec.ofNat 64 ((a.toNat * 2 ^ 64 + b.toNat) / c.toNat)
  | .rem2, a, b, c => BitVec.ofNat 64 ((a.toNat * 2 ^ 64 + b.toNat) % c.toNat)
  | .clmulLo, a, b, _ => BitVec.ofNat 64 (clmulAux 64 a.toNat b.toNat)
  | .clmulHi, a, b, _ => BitVec.ofNat 64 (clmulAux 64 a.toNat b.toNat >>> 64)
  | .sbox inv, a, _, _ => BitVec.ofNat 64 ((if inv then GF8.sboxInv else GF8.sbox) (a.toNat % 256))
  | .mixColumn inv, a, _, _ => BitVec.ofNat 64 (if inv then GF8.mix 14 11 13 9 a.toNat else GF8.mix 2 3 1 1 a.toNat)

end Isa
