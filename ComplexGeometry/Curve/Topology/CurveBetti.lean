module

public import ComplexGeometry.Curve.Divisor.DivisorCech
public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import ComplexGeometry.Curve.Sphere.ChartComparison
public import ComplexGeometry.Curve.Sphere.Transition
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# Betti numbers and the genus-zero criterion for compact connected curves

The genus uses coherent cohomology and the Betti number uses integral
singular homology. The target of the biholomorphism carries the same
two preferred charts as the hyperplane bundle.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped ENat RiemannSphere

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

theorem firstBettiNumber_eq_two_mul_curveGenus :
    firstBettiNumber B = ((2 * curveGenus B : ℕ) : ℕ∞) := by
  let : TauCeti.FiniteCWType B := inferInstance
  let : FiniteDimensional ℚ (RationalHomology B 1) :=
    TauCeti.finite_singularHomology_of_finiteCWType B (ModuleCat.of ℚ ℚ) 1
  rw [show firstBettiNumber B = bettiNumber B 1 from rfl,
    bettiNumber_eq_finrank_rational]
  have h := (TauCeti.complexHomologicalOrientation B).two_mul_genus_eq_finrank_singularHomology_one
    Complex.finrank_real_complex
  rw [← TauCeti.RiemannSurface.analyticGenus_eq_genus,
    CurveDivisor.analyticGenus_eq_curveGenus] at h
  exact congrArg (fun n : ℕ ↦ (n : ℕ∞)) h.symm

theorem curveGenus_eq_zero_iff_sphere :
    curveGenus B = 0 ↔ Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  rw [← CurveDivisor.analyticGenus_eq_curveGenus]
  rw [RiemannSphere.sphereCharts_eq_onePoint]
  exact TauCeti.RiemannSurface.analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint

theorem firstBettiNumber_eq_zero_iff_sphere :
    firstBettiNumber B = 0 ↔ Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  rw [← curveGenus_eq_zero_iff_sphere, firstBettiNumber_eq_two_mul_curveGenus]
  simp

end ComplexGeometry
