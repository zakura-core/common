import Isa.X86.Decode.Fields
/-! # Rows of the decoder: arithmetic on doubles -/
namespace Isa.X86.Dec
open Core

def vexDoubles : List VRow := [
  { map := 1, pp := 1, op := 0x58,
    ins bs h := vI .vaddpd (vexOps bs h) },
  { map := 1, pp := 1, op := 0x59,
    ins bs h := vI .vmulpd (vexOps bs h) },
  { map := 1, pp := 1, op := 0x5c,
    ins bs h := vI .vsubpd (vexOps bs h) },
  { map := 2, pp := 1, op := 0x98, w := some true,
    ins bs h := vI .vfmadd132pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0x9a, w := some true,
    ins bs h := vI .vfmsub132pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0x9c, w := some true,
    ins bs h := vI .vfnmadd132pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0x9e, w := some true,
    ins bs h := vI .vfnmsub132pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xa8, w := some true,
    ins bs h := vI .vfmadd213pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xaa, w := some true,
    ins bs h := vI .vfmsub213pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xac, w := some true,
    ins bs h := vI .vfnmadd213pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xae, w := some true,
    ins bs h := vI .vfnmsub213pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xb8, w := some true,
    ins bs h := vI .vfmadd231pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xba, w := some true,
    ins bs h := vI .vfmsub231pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xbc, w := some true,
    ins bs h := vI .vfnmadd231pd (vexOps bs h) },
  { map := 2, pp := 1, op := 0xbe, w := some true,
    ins bs h := vI .vfnmsub231pd (vexOps bs h) }]

end Isa.X86.Dec
