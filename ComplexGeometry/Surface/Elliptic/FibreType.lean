module

public import ComplexGeometry.Algebra.IntersectionMatrix.LargeGraphShape

/-! # Names of Kodaira fibre types -/

@[expose] public section

namespace ComplexGeometry

/-- Names for Kodaira fibre types, including the low-component cases. -/
inductive KodairaFibreType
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
def IntersectionMatrix.LargeGraphKind.toKodairaFibreType :
    IntersectionMatrix.LargeGraphKind → KodairaFibreType
  | .cycle n => .I n
  | .star n => .IStar n
  | .ivStar => .IVStar
  | .iiiStar => .IIIStar
  | .iiStar => .IIStar

/-- Different large graph kinds have different Kodaira type names. -/
theorem IntersectionMatrix.LargeGraphKind.toKodairaFibreType_injective :
    Function.Injective IntersectionMatrix.LargeGraphKind.toKodairaFibreType := by
  intro a b h
  cases a <;> cases b <;> simp_all [toKodairaFibreType]

end ComplexGeometry
