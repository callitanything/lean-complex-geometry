module

public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Frame.LocalFrame

/-!
# Local parameters for a point on a complex curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] (b : B) {D : Opens B}
  (e : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b)

/-- The local equation of the point divisor in the chart centered at that point. -/
def fiberParameter : HolomorphicFunction ℂ D :=
  (CurveDivisor.line (CurveDivisor.point b)).localCoeffEquiv e
    ((CurveDivisor.line (CurveDivisor.point b)).toOpen D
      (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)))

/-- The distinguished local equation vanishes at its center. -/
theorem fiberParameter_zero (hb : b ∈ D) :
    fiberParameter b e ⟨b, hb⟩ = 0 := by
  change (CurveDivisor.line (CurveDivisor.point b)).localCoeffEquiv e
    ((CurveDivisor.line (CurveDivisor.point b)).toOpen D
      (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b))) ⟨b, hb⟩ = 0
  rw [LineCocycle.localCoeffEquiv_toOpen,
    (CurveDivisor.line (CurveDivisor.point b)).coeff_eq_zero_iff _ (e hb)]
  exact (CurveDivisor.isPointSection b).at_point

/-- The distinguished local equation is nonzero away from its center. -/
theorem fiberParameter_ne_zero (x : D) (hx : x.val ≠ b) :
    fiberParameter b e x ≠ 0 := by
  change (CurveDivisor.line (CurveDivisor.point b)).localCoeffEquiv e
    ((CurveDivisor.line (CurveDivisor.point b)).toOpen D
      (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b))) x ≠ 0
  rw [LineCocycle.localCoeffEquiv_toOpen]
  exact ((CurveDivisor.line (CurveDivisor.point b)).coeff_eq_zero_iff _ (e x.property)).not.mpr
    ((CurveDivisor.isPointSection b).away x.val hx)

end ComplexGeometry
