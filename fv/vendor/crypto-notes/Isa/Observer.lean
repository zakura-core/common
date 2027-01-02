import Isa.X86.Scalar
import Isa.X86.Vector
import Isa.A64.Sem
/-!
# What an observer of timing is shown

Every observer sees the address of each instruction and the address, size and direction of its access to memory (`Event`).
A rule names further words on which time may depend; an observer is a list of rules.  A word is an expression over the state before
the instruction and the loaded words.
-/
namespace Isa.Core
open X86 X86.Vec

/-- A plain move from memory at register + constant. -/
def Instr.plainLoad (i : Instr) : Bool :=
  match i.mn, i.ops with
  | .s .mov, [.r _ w, .mem m] => 32 ≤ w && m.base.isSome && m.index.isNone
  | .s .movzx, [_, .mem m] => m.size == 1 && m.base.isSome && m.index.isNone
  | .s .pop, _ | .s .leave, _ => true
  | _, _ => false

/-- Instructions that move elements between places, and are taken to read a memory operand whole under any mask. -/
def Instr.readsWhole (i : Instr) : Bool :=
  match i.mn with
  | .v m =>
    [.vpsllw, .vpslld, .vpsllq, .vpsrlw, .vpsrld, .vpsrlq, .vpsraw, .vpsrad, .vpsraq].contains m && !i.ops.any (· matches .imm _) ||
    [.vinserti128, .vinsertf128, .vinserti64x2, .vinsertf64x2, .vinserti32x4, .vinsertf32x4, .vinserti64x4, .vinsertf64x4,
     .vmovddup, .vmovshdup, .vmovsldup, .vpackuswb, .vpackusdw, .vpacksswb, .vpackssdw, .vpmaddwd, .vpmaddubsw,
     .vpunpcklbw, .vpunpckhbw, .vpunpcklwd, .vpunpckhwd, .vpunpckldq, .vpunpckhdq, .vpunpcklqdq, .vpunpckhqdq,
     .vunpcklps, .vunpckhps, .vunpcklpd, .vunpckhpd, .vpshufb, .vpshufd, .vshufpd, .vshufps, .vpermilpd, .vpermilps,
     .vpalignr, .valignd, .valignq, .vshufi64x2, .vshuff64x2, .vshufi32x4, .vshuff32x4,
     .vpermb, .vpermw, .vpermd, .vpermq, .vpermps, .vpermpd, .vpermi2b, .vpermi2w, .vpermi2d, .vpermi2q, .vpermi2ps, .vpermi2pd,
     .vpermt2b, .vpermt2w, .vpermt2d, .vpermt2q, .vpermt2ps, .vpermt2pd, .vpmultishiftqb, .vgf2p8affineqb].contains m
  | _ => false

/-- The operands that a vector multiplication of integers reads. -/
def Instr.factors (i : Instr) : List Operand :=
  match i.mn with
  | .v .vpmuludq | .v .vpmuldq | .v .vpmullq | .v .vpmulld | .v .vpmullw | .v .vpmulhw | .v .vpmulhuw | .v .vpmulhrsw
  | .v .vpmaddwd | .v .vpmaddubsw => i.ops.tail
  | .v .vpmadd52luq | .v .vpmadd52huq | .v .vpdpwssd | .v .pmullw => i.ops
  | _ => []

namespace Shows
variable (i : Instr) (μ : Micro)

def x (w : Nat) (n : A64.Reg) : List E := (A64.rd w n).toList

/-- The word that a plain load reads, except in code marked as for public data: on Ice Lake the time of such a load depends on it. -/
def reload : List E := if i.plainLoad && !i.forPublic then [.m 0] else []

/-- The address of a prefetch. -/
def prefetch : List E :=
  match i.mn with
  | .v m => if [.prefetcht0, .prefetcht1, .prefetcht2, .prefetchnta, .prefetchw].contains m then (memOf i.ops).toList.map (·.addr) else []
  | .a (.prfm a) => a.eval.toList.map (·.1)
  | _ => []

/-- The mask that says which bits or elements move. -/
def bitMask : List E :=
  match i.mn, i.ops with
  | .s m, [_, .r _ w, t] => if m matches .pdep | .pext then (t.read w).toList else []
  | .v m, _ => if [.vpexpandq, .vpcompressb, .vpcompressw, .vpcompressd].contains m then [kreg i.mask] else []
  | _, _ => []

/-- The mask of an access to memory, where it may let the processor skip a part. -/
def accessMask : List E := if i.mask ≠ 0 ∧ (memOf i.ops).isSome ∧ !i.readsWhole then [kreg i.mask] else []

/-- The predicate that governs an SVE instruction on vectors. -/
def predicate : List E :=
  match i.mn with
  | .a (.zload _ _ _ g _) | .a (.zp _ _ _ _ g ..) | .a (.zsel _ _ _ g ..) | .a (.zcmpImm _ _ _ _ g ..) | .a (.zsplice _ _ _ g _) => [A64.pl g]
  | _ => []

/-- The operands of a vector multiplication, unless MXCSR is 0x1fbf. -/
def vectorMul : List E :=
  i.factors.flatMap fun o => (List.range (width (i.ops.headD default) / 64)).map fun l =>
    .mux (.xor (.reg Loc.mxcsr) (.c 0x1fbf)) (lane o 64 l) zero

/-- The word and the count of rep stosq. -/
def stringStore : List E := if i.mn matches .s .repStosq then [.reg rax, .reg rcx] else []

/-- Dividend and divisor. -/
def division : List E :=
  match i.mn with
  | .s .div => i.ops.flatMap fun s => s.width.toList.flatMap fun w => (E.reg rdx).trunc w :: (E.reg rax).trunc w :: (s.read w).toList
  | .a (.udiv sf _ n m) => x (A64.width sf) n ++ x (A64.width sf) m
  | _ => []

/-- The source of urshr, which Arm does not list as taking a time independent of data under DIT. -/
def urshr : List E :=
  match i.mn with
  | .a (.vshift .urshr _ _ _ n _) => [A64.lane n 0, A64.lane n 1]
  | _ => []

/-- The factors of sdot and udot, which only some releases of Arm's list contain. -/
def dot : List E :=
  match i.mn with
  | .a (.dot _ _ _ n m _) => [A64.lane n 0, A64.lane n 1, A64.lane m 0, A64.lane m 1]
  | _ => []

/-- The source of fmov between a general and a vector register, which Arm does not list. -/
def fmov : List E :=
  match i.mn with
  | .a (.fmovGen toV _ n) => if toV then x 64 n else [A64.lane n 0]
  | .a (.fmovW toV _ n) => if toV then x 32 n else [(A64.lane n 0).trunc 32]
  | _ => []

/-- The count of a shift or rotation of a general register or of memory by a register. -/
def shiftCount : List E :=
  match i.mn, i.ops with
  | .s m, d :: r =>
    match r.getLast? with
    | some (.r n _) =>
      if m matches .shl | .shr | .sar | .rol | .ror | .shld | .shrd | .shlx | .shrx | .sarx then d.width.toList.map fun w => (E.reg n).ext 0 (countBits w) else []
    | _ => []
  | .a (.shiftv _ sf _ _ m), _ => (x 64 m).map (·.ext 0 (if sf then 6 else 5))
  | _, _ => []

/-- The upper 32 bits of both factors of a multiplication of 64-bit words in general registers. -/
def highHalves : List E :=
  let read := fun (l : List Operand) => if i.ops.head?.bind (·.width) = some 64 then l.filterMap (·.read 64) else []
  List.map (·.shr 32) <| match i.mn with
    | .s .mul | .s .imul => read (if i.ops.length = 1 then .r rax 64 :: i.ops else i.ops.drop (i.ops.length - 2))
    | .s .mulx => read (.r rdx 64 :: i.ops.drop 2)
    | .a (.madd _ true _ n m _) | .a (.mulh _ _ n m) => x 64 n ++ x 64 m
    | _ => []

/-- The words stored by an instruction that moves the stack pointer. -/
def pushed : List E := if μ.sets.any (fun p => p.1 == rsp || p.1 == A64.spLoc) then μ.acc.toList.flatMap (·.store) else []

/-- Whether a branch is taken. -/
def branch : List E :=
  match μ.next with
  | .branch c _ => [.op1 .eqz c]
  | _ => []

end Shows

def LeakRule.shows (i : Instr) (μ : Micro) : LeakRule → List E
  | .reload => Shows.reload i | .prefetch => Shows.prefetch i | .bitMask => Shows.bitMask i | .accessMask => Shows.accessMask i
  | .predicate => Shows.predicate i | .vectorMul => Shows.vectorMul i | .stringStore => Shows.stringStore i | .division => Shows.division i
  | .urshr => Shows.urshr i | .dot => Shows.dot i | .fmov => Shows.fmov i | .shiftCount => Shows.shiftCount i | .highHalves => Shows.highHalves i
  | .pushed => Shows.pushed μ | .branch => Shows.branch μ

def LeakRule.all : List LeakRule :=
  [.reload, .prefetch, .bitMask, .accessMask, .predicate, .vectorMul, .stringStore, .division, .urshr, .dot, .fmov, .shiftCount, .highHalves, .pushed, .branch]

/-- The words that the instruction i with the effect μ shows to its observer. -/
def Instr.shown (i : Instr) (μ : Micro) : List E := LeakRule.all.flatMap fun r => if i.sees.contains r then r.shows i μ else []

end Isa.Core
