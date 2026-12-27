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

/- Local register forms for Hinoki. Append after upstream rows to keep their
priority. See ../../EXTENSIONS.md for platform assumptions and test coverage. -/
def tzcnt64 : HRow where
  is bs h := h.f3 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xbc#8 &&
    (h.rm bs (h.k + 1)).isReg
  len _ h := h.k + 2
  ins bs h := sI .tzcnt [.r (reg4 h.r (regF bs (h.k + 1))) 64, (h.rm bs (h.k + 1)).op 64]

def hinokiVex : List VRow := [
  { map := 3, pp := 1, op := 0x44, l := some false, reg := some true, imm := 1,
    ins bs h := vI .vpclmulqdq (vexOps bs h ++ [.imm ((bs.getD (h.k + 1) 0#8).setWidth 64)]) },
  { map := 1, pp := 1, op := 0x73, l := some false, reg := some true, digit := some 7, imm := 1,
    ins bs h := vI .vpslldq (vexShOps bs h) }]

def legacyRows : List HRow := legacyMoves ++ legacyAlu ++ legacyBits ++ legacyCompiled ++ legacyRare ++ legacyMixed ++ [tzcnt64]
def vexRows : List VRow := vexBits ++ vexMoves ++ vexArith ++ vexVMoves ++ vexPerm ++ vexLanes ++ vexProducts ++ vexBlocks ++ vexShuffles ++ vexMasks ++ vexMixed ++ vexDoubles ++ hinokiVex
def evexRows : List ERow := evexArith ++ evexBits ++ evexVMoves ++ evexPerm ++ evexLanes ++ evexProducts ++ evexBlocks ++ evexShuffles ++ evexMasks ++ evexMixed

/-- Long no-ops with a segment prefix, as assemblers pad -/
def longNops : List Bytes := [[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0], [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]]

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
