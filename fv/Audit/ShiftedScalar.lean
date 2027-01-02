import Kernels.BinaryField.ShiftedScalarPacked

open Kernels.BinaryField.ShiftedScalar in
def Audit.shiftedScalar : List Lean.Name := [
  ``cl_eq, ``shifted, ``value_eq, ``precompute128_eq, ``short,
  ``mulConst128_eq, ``mulConst256_eq, ``tail]
