module

public import ComplexGeometry.Curve.RiemannRoch.EffectiveEulerNumber
public import ComplexGeometry.LineBundle.Euler.TensorAdditivity
public import ComplexGeometry.Curve.Point.Twist
public import ComplexGeometry.Topology.Cohomology.Support.TopEvaluation
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor

/-!
# Analytic degree equals the Euler number on a compact Riemann surface

Twisting by a multiple of a single point reduces the statement to the
section-index formula on two effective lines.
-/

public section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  (L : LineCocycle ℂ B ι)

theorem eulerNumber_tensor (K : LineCocycle ℂ B κ) :
    (L.tensor K).eulerNumber = L.eulerNumber + K.eulerNumber := by
  unfold eulerNumber
  rw [eulerClass_tensor, map_add]
  rfl

variable [ConnectedSpace B]

/-- On a compact connected complex curve, the Euler number equals the degree. -/
theorem eulerNumber_eq_degree : L.eulerNumber = L.degree := by
  obtain ⟨D, hD, t, ht⟩ := L.exists_common_effective_twist (Classical.choice inferInstance)
  have h := (L.tensor (line D)).eulerNumber_eq_degree_of_section ht
  rw [eulerNumber_tensor, degree_tensor,
    (line D).eulerNumber_eq_degree_of_section (canonicalSection_ne_zero D hD)] at h
  exact add_right_cancel h

/-- On a compact connected complex curve, the Euler class vanishes exactly when the degree is zero. -/
theorem eulerClass_eq_zero_iff_degree_eq_zero :
    L.eulerClass = 0 ↔ L.degree = 0 := by
  have he := (bijective_evalFundamentalClass (complexHomologicalOrientation B)
    Complex.finrank_real_complex Singular.integerCoefficients.{0}).1
  rw [← he.eq_iff, map_zero, ← ULift.down_injective.eq_iff, ← L.eulerNumber_eq_degree]
  rfl

end ComplexGeometry.LineCocycle
