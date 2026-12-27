import Hinoki.Row
import Spec.TracePacking

namespace Hinoki
open Isa Isa.Core Spec.TracePacking

def view (m : Mem) (p : W) : Row := weight m p

def buffers (s : State) : Rows :=
  ⟨view s.mem (s.reg 4), view s.mem (s.reg 14)⟩

theorem view_frame {m n : Mem} {p : W} (fits : p.toNat + 2048 ≤ 2^64)
    (h : ∀ a, Within a p 2048 → n a = m a) : view n p = view m p := by
  funext i
  have off := address_nat fits i
  have word (k : Nat) : n.word (address p i) 16 k = m.word (address p i) 16 k := by
    apply Abi.word_congr
    intro j _ hj
    apply h
    rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, off]
    omega
  rw [view, view, weight, weight, word, word]

end Hinoki
