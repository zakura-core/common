import Machine.Indirect

namespace Machine.Indirect
open Isa Isa.Core

/-- At PC 0x100, FF 15 EA FF FF FF reads a pointer at 0xf0. Give RSP
the value 0xf8, so the return address overwrites the pointer. The jump
must still use the old value. This also checks sign extension, endianness,
the two event PCs and the one-instruction step count. -/
private def overlap :=
  let m : Mem := fun _ => 0
  let code := (m.write 0x100 6 [0xffffffea15ff]).write 0xf0 8 [0x12345678]
  let s : State := ⟨fun r => if r = 4 then 0xf8 else 0, code, 0x100⟩
  (run 1 (fun _ _ => 0) s).map fun (t,es) =>
    (t.rip, t.reg 4, t.mem.word 0xf0 8 0, es)

set_option maxHeartbeats 2000000 in
theorem readBeforeWrite :
    overlap = some (0x12345678, 0xf0, 0x106,
      [⟨0x100,0xf0,8,false,[0x12345678]⟩, ⟨0x100,0xf0,8,true,[]⟩]) := by
  decide +kernel

end Machine.Indirect
