module

public import ComplexGeometry.Algebra.IntersectionMatrix.LargeGraphShape
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Names of Kodaira fiber types -/

@[expose] public section

namespace ComplexGeometry

/-- Names for Kodaira fiber types, including the low-component cases. -/
inductive KodairaFiberType
  | I (n : ℕ)
  | II
  | III
  | IV
  | IStar (n : ℕ)
  | IVStar
  | IIIStar
  | IIStar
  deriving DecidableEq

/-- The natural inclusion of large graph kinds into all Kodaira type names. -/
def IntersectionMatrix.LargeGraphKind.toKodairaFiberType :
    IntersectionMatrix.LargeGraphKind → KodairaFiberType
  | .cycle n => .I n
  | .star n => .IStar n
  | .ivStar => .IVStar
  | .iiiStar => .IIIStar
  | .iiStar => .IIStar

/-- Different large graph kinds have different Kodaira type names. -/
theorem IntersectionMatrix.LargeGraphKind.toKodairaFiberType_injective :
    Function.Injective IntersectionMatrix.LargeGraphKind.toKodairaFiberType := by
  intro a b h
  cases a <;> cases b <;> simp_all [toKodairaFiberType]

end ComplexGeometry
