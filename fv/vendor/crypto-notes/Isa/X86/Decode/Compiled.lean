import Isa.X86.Decode.Fields
/-! # Rows of the decoder: forms of compiled code -/
namespace Isa.X86.Dec
open Core

def sse2Mn (b : BitVec 8) : Option VMn :=
  [(0x6f#8, VMn.movdqa), (0x6c, .punpcklqdq), (0xfd, .paddw), (0xfe, .paddd), (0xd4, .paddq), (0xf9, .psubw), (0xfa, .psubd), (0xfb, .psubq), (0xd5, .pmullw), (0xdb, .pand), (0xeb, .por)].lookup b
def sse2Sh (b : BitVec 8) (d : BitVec 3) : Option VMn :=
  [((0x71#8, 2#3), VMn.psrlw), ((0x71, 6), .psllw), ((0x72, 2), .psrld), ((0x72, 6), .pslld), ((0x73, 2), .psrlq), ((0x73, 6), .psllq)].lookup (b, d)

/-- forms of compiled code -/
def legacyCompiled : List HRow := [
  { is bs h := h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8).toNat / 16 == 9 && ccOk ((bs.getD h.k 0#8).toNat % 16) && (h.rm bs (h.k + 1)).isReg && regF bs (h.k + 1) == 0#3,
    len bs h := h.k + 2,
    ins bs h := sI (.set (ccOf ((bs.getD h.k 0#8).toNat % 16))) [.r (reg8 h.rex (h.rm bs (h.k + 1)).n) 8] },
  { is bs h := h.plain && h.op == 0x6b#8 && !h.w,
    len bs h := (h.rm bs h.k).fin + 1,
    ins bs h := sI .imul [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs h.k).op 32, immOf 32 ((imm bs (h.rm bs h.k).fin 1).signExtend 64)] },
  { is bs h := h.plain && h.op == 0x69#8 && !h.w,
    len bs h := (h.rm bs h.k).fin + 4,
    ins bs h := sI .imul [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs h.k).op 32, immOf 32 ((imm bs (h.rm bs h.k).fin 4).signExtend 64)] },
  { is bs h := h.plain && h.op == 0xc1#8 && (h.rm bs h.k).isReg && regF bs h.k == 0#3 && decide (0 < (bs.getD (h.k + 1) 0#8).toNat % h.os),
    len bs h := h.k + 2,
    ins bs h := sI .rol [.r (h.rm bs h.k).n h.os, .imm ((bs.getD (h.k + 1) 0#8).setWidth 64)] },
  { is bs h := h.plain && h.op == 0xd3#8 && (h.rm bs h.k).isReg && (regF bs h.k == 4#3 || regF bs h.k == 5#3 || regF bs h.k == 0#3 && h.w),
    len bs h := h.k + 1,
    ins bs h := sI (if regF bs h.k = 0#3 then .rol else shMn (regF bs h.k)) [.r (h.rm bs h.k).n h.os, .r 1 8] },
  { is bs h := h.plain && h.op == 0xf7#8 && (h.rm bs h.k).isReg && (regF bs h.k == 2#3 || h.w && (regF bs h.k == 4#3 || regF bs h.k == 6#3)),
    len bs h := h.k + 1,
    ins bs h := sI (if regF bs h.k = 2#3 then .not else if regF bs h.k = 4#3 then .mul else .div) [.r (h.rm bs h.k).n h.os] },
  { is bs h := h.plain && h.op == 0xff#8 && (h.rm bs h.k).isReg && regF bs h.k == 2#3,
    len bs h := h.k + 1,
    ins bs h := sI .call [.r (h.rm bs h.k).n 64] },
  { is bs h := h.o66 && !h.f2 && !h.f3 && !h.w && h.op == 0x89#8 && !(h.rm bs h.k).isReg,
    len bs h := (h.rm bs h.k).fin,
    ins bs h := sI .mov [(h.rm bs h.k).op 16, .r (reg4 h.r (regF bs h.k)) 16] },
  { is bs h := h.o66 && !h.f2 && !h.f3 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6e#8 && (h.rm bs (h.k + 1)).isReg,
    len bs h := h.k + 2,
    ins bs h := vI .movq [.v (reg4 h.r (regF bs (h.k + 1))) 128, .r (h.rm bs (h.k + 1)).n 64] },
  { is bs h := !h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6f#8 && !(h.rm bs (h.k + 1)).isReg,
    len bs h := (h.rm bs (h.k + 1)).fin,
    ins bs h := vI .movdqu [.v (reg4 h.r (regF bs (h.k + 1))) 128, .mem (h.rm bs (h.k + 1)).m] },
  { is bs h := !h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x7f#8 && !(h.rm bs (h.k + 1)).isReg,
    len bs h := (h.rm bs (h.k + 1)).fin,
    ins bs h := vI .movdqu [.mem (h.rm bs (h.k + 1)).m, .v (reg4 h.r (regF bs (h.k + 1))) 128] },
  { is bs h := h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (sse2Mn (bs.getD h.k 0#8)).isSome && (h.rm bs (h.k + 1)).isReg,
    len bs h := h.k + 2,
    ins bs h := vI ((sse2Mn (bs.getD h.k 0#8)).getD .pand) [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128] },
  { is bs h := h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x70#8 && (h.rm bs (h.k + 1)).isReg,
    len bs h := h.k + 3,
    ins bs h := vI .pshufd [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)] },
  { is bs h := h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (sse2Sh (bs.getD h.k 0#8) (regF bs (h.k + 1))).isSome && (h.rm bs (h.k + 1)).isReg,
    len bs h := h.k + 3,
    ins bs h := vI ((sse2Sh (bs.getD h.k 0#8) (regF bs (h.k + 1))).getD .psllw) [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)] }]

end Isa.X86.Dec
