module

public import ComplexGeometryHRR.SurfaceCupComponents
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Defs

@[expose] public section

/-! The weight-two cancellation for a rank-two dual. -/
noncomputable section
namespace IndexInterop

/-- The linear and quadratic characteristic relations cancel the first-Chern square. -/
theorem dual_weight_two_ring {R : Type} [CommRing R] (t c a d z : R)
    (ht : 2 * t = c) (ha : 2 * a = c * c - 2 * d) :
    2 * (2 * z + (-c) * t + a) = 4 * z - 2 * d := by
  linear_combination (-c) * ht + ha

end IndexInterop
