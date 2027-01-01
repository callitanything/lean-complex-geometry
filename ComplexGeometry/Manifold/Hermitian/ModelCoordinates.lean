module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear coordinates on the model space
-/

@[expose] public section
noncomputable section

namespace ComplexGeometry

/-- An arbitrary fixed choice of complex linear coordinates on a finite-dimensional space. It
transports results from manifolds modeled on `ℂⁿ`. No property of the choice is stated: on `ℂⁿ` it
need not be the identity. -/
def modelCoordinates (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

end ComplexGeometry
