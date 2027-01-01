import Artifacts.HinokiSelfCheck.ShiftedAvxWitness

open Artifacts.HinokiSelfCheck.ShiftedAvx in
def Audit.shiftedAvx : List Lean.Name := [
  ``layout, ``raw_eq, ``calculate, ``start, ``groupBody, ``pairBody, ``body,
  ``singleLayout, ``single, ``short, ``oddLayout, ``odd, ``enter, ``dispatch,
  ``leave, ``All, ``unchanged, ``linkedResidue, ``possible]
