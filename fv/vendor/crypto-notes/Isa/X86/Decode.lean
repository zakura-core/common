import Isa.X86.Decode.Words
import Isa.X86.Decode.Compiled
import Isa.X86.Decode.Rare
import Isa.X86.Decode.Lanes
import Isa.X86.Decode.Products
import Isa.X86.Decode.Blocks
import Isa.X86.Decode.Shuffles
import Isa.X86.Decode.Masks
import Isa.X86.Decode.Doubles
import Isa.X86.Decode.Mixed
/-!
# From bytes to instructions

`decode` reads the instruction at the start of a list of bytes, with its length.  Addresses of code and data count from the following instruction.
An encoding that no row has is not read.
-/
namespace Isa.X86
open Core Dec

/- Local forms for Hinoki. Append after upstream rows to keep their
priority. See ../../EXTENSIONS.md for platform assumptions and test coverage. -/
def tzcnt64 : HRow where
  is bs h := h.f3 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xbc#8 &&
    (h.rm bs (h.k + 1)).isReg
  len _ h := h.k + 2
  ins bs h := sI .tzcnt [.r (reg4 h.r (regF bs (h.k + 1))) 64, (h.rm bs (h.k + 1)).op 64]

def hinokiVex : List VRow := [
  { map := 1, pp := 0, op := 0x57, l := some false, reg := some true,
    ins bs h := vI .vxorps (vexOps bs h) },
  { map := 1, pp := 0, op := 0x11, l := some true, reg := some false, v := false,
    ins bs h := vI .vmovups [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl] },
  { map := 3, pp := 1, op := 0x44, reg := some true, imm := 1,
    ins bs h := vI .vpclmulqdq (vexOps bs h ++ [.imm ((bs.getD (h.k + 1) 0#8).setWidth 64)]) },
  { map := 1, pp := 1, op := 0x73, l := some false, reg := some true, digit := some 7, imm := 1,
    ins bs h := vI .vpslldq (vexShOps bs h) }]

/-- Legacy SSE forms from the PCLMUL-only build. The upstream decoder
already handles MOVDQA between registers. -/
def hinokiLegacy : List HRow := [
  { is bs h := h.o66 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6f#8 &&
      !(h.rm bs (h.k + 1)).isReg,
    len bs h := (h.rm bs (h.k + 1)).fin,
    ins bs h := vI .movdqa [.v (reg4 h.r (regF bs (h.k + 1))) 128, .mem (h.rm bs (h.k + 1)).m] },
  { is bs h := h.o66 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x3a#8 &&
      bs.getD (h.k + 1) 0#8 == 0x44#8 && (h.rm bs (h.k + 2)).isReg,
    len _ h := h.k + 4,
    ins bs h := vI .pclmulqdq [.v (reg4 h.r (regF bs (h.k + 2))) 128,
      .v (h.rm bs (h.k + 2)).n 128, .imm ((bs.getD (h.k + 3) 0#8).setWidth 64)] },
  { is bs h := h.o66 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x73#8 &&
      regF bs (h.k + 1) == 7#3 && (h.rm bs (h.k + 1)).isReg,
    len _ h := h.k + 3,
    ins bs h := vI .pslldq [.v (h.rm bs (h.k + 1)).n 128,
      .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)] }]

/-- The exact scalar forms used to select a bit of the target in
trace_packing::reduce. Keep other widths and high byte registers out. -/
def hinokiSelect : List HRow := [
  { is bs _ := [0x4d, 0x0f, 0xa5, 0xc2].isPrefixOf bs,
    len _ _ := 4, ins _ _ := sI .shld [.r 10 64, .r 8 64, .r 1 8] },
  { is bs _ := [0x4d, 0x0f, 0xa5, 0xcb].isPrefixOf bs,
    len _ _ := 4, ins _ _ := sI .shld [.r 11 64, .r 9 64, .r 1 8] },
  { is bs _ := [0xf6, 0xc1, 0x40].isPrefixOf bs,
    len _ _ := 3, ins _ _ := sI .test [.r 1 8, .imm 0x40] }]

def legacyRows : List HRow := legacyMoves ++ legacyAlu ++ legacyBits ++ legacyCompiled ++ legacyRare ++ legacyMixed ++ [tzcnt64] ++ hinokiLegacy ++ hinokiSelect
def vexRows : List VRow := vexBits ++ vexMoves ++ vexArith ++ vexVMoves ++ vexPerm ++ vexLanes ++ vexProducts ++ vexBlocks ++ vexShuffles ++ vexMasks ++ vexMixed ++ vexDoubles ++ hinokiVex
def evexRows : List ERow := evexArith ++ evexBits ++ evexVMoves ++ evexPerm ++ evexLanes ++ evexProducts ++ evexBlocks ++ evexShuffles ++ evexMasks ++ evexMixed

/-- Long no-ops with a segment prefix, as assemblers pad -/
def longNops : List Bytes := [[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0], [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
  [0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
  [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]]

/-- The first row that fits -/
def look (bs : Bytes) : Option (Instr × Nat) :=
  match ehd bs, vhd bs, hd bs with
  | some h, _, _ => (evexRows.find? (·.is bs h)).map fun r => (r.ins bs h, r.len bs h)
  | _, some h, _ => (vexRows.find? (·.is bs h)).map fun r => (r.ins bs h, r.len bs h)
  | _, _, some h => if h.op = 0x62#8 ∨ h.op = 0xc4#8 ∨ h.op = 0xc5#8 then none else (legacyRows.find? (·.is bs h)).map fun r => (r.ins bs h, r.len bs h)
  | _, _, _ => (longNops.find? (·.isPrefixOf bs)).map fun n => (sI .nop [], n.length)

/-- The shortest start of the bytes that a row reads whole; what lies behind it has no part. -/
def decode (bs : Bytes) : Option (Instr × Nat) :=
  (List.range' 1 15).findSome? fun n => (look (bs.take n)).filter fun y => y.2 == n && n ≤ bs.length

theorem decode_append {l t : Bytes} {i} (h : decode l = some (i, l.length)) : decode (l ++ t) = some (i, l.length) := by
  obtain ⟨a, n, b, e, hn, ha⟩ := List.findSome?_eq_some_iff.1 h
  have same (k) (hk : k ≤ l.length) : ((look ((l ++ t).take k)).filter fun y => y.2 == k && k ≤ (l ++ t).length) = (look (l.take k)).filter fun y => y.2 == k && k ≤ l.length := by
    rw [List.take_append_of_le_length hk, List.length_append, decide_eq_true hk, decide_eq_true (Nat.le_add_right_of_le hk)]
  have en : l.length = n := beq_iff_eq.1 (Bool.and_eq_true .. ▸ (Option.filter_eq_some_iff.1 hn).2).1
  have lt (k) (hk : k ∈ a) : k < n := List.pairwise_append.1 (e ▸ List.pairwise_lt_range' (s := 1) (n := 15)) |>.2.2 k hk n (.head _)
  exact List.findSome?_eq_some_iff.2 ⟨a, n, b, e, (same n (by omega)).trans hn, fun k hk => (same k (by have := lt k hk; omega)).trans (ha k hk)⟩

end Isa.X86
