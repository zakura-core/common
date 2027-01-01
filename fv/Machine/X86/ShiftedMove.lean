import Machine.Scan

namespace Machine.X86ShiftedMove
open Isa Isa.Core
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

private def bytes : List Byte := [0xf2,0x0f,0x10,0xcb]

/-- The low word comes from XMM3. The other seven words stay intact. -/
theorem decoded :
    Machine.decode ⟨false,bytes ++ [0x90],[],[]⟩ 0 =
      some ({sets := [(Loc.v 1 0, .reg (Loc.v 3 0)),(Loc.v 1 1, .reg (Loc.v 1 1))]},4) := by
  decide +kernel

theorem reject :
    X86.decode (bytes.take 3)=none ∧ X86.decode [0xf2,0x0f,0x10,0xca]=none ∧
    X86.decode [0xf2,0x0f,0x10,0x0b]=none := by
  decide +kernel

end Machine.X86ShiftedMove
