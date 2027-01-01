module

public import ComplexGeometry.Curve.Divisor.DivisorCech
public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import ComplexGeometry.Curve.Sphere.ChartComparison
public import ComplexGeometry.Curve.Sphere.Transition
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import ComplexGeometry.Manifold.Hermitian.Hodge
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso

/-!
# Betti numbers of compact curves and the genus-zero criterion

The genus uses coherent cohomology and the Betti number uses integral
singular homology. The genus-zero criterion assumes connectedness. The target of the
biholomorphism carries the same two preferred charts as the hyperplane bundle.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped ENat RiemannSphere TauCeti.ComplexManifold

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- The genus defined by coherent cohomology is the dimension of the first cohomology of the
structure sheaf. -/
theorem curveGenus_eq_finrank_holomorphicCohomology :
    curveGenus B = Module.finrank ℂ (holomorphicCohomology ℂ B 1) :=
  (moduleCohomologyEquiv 1 (LineCocycle.trivialModuleIso ℂ B)).finrank_eq

omit [ConnectedSpace B] in
/-- The first Betti number of a compact Hausdorff complex curve is twice the dimension of the first
cohomology of its structure sheaf, which defines its genus. The curve need not be connected. -/
theorem firstBettiNumber_eq_two_mul_curveGenus :
    firstBettiNumber B = ((2 * curveGenus B : ℕ) : ℕ∞) := by
  have hK : ∃ g : HermitianMetric ℂ B, g.IsKahler := by
    obtain ⟨g⟩ := HermitianMetric.nonempty (E := ℂ) (M := B)
    refine ⟨g, ?_⟩
    change TauCeti.mextDerivₗ 𝓘(ℝ, ℂ) 2 g.fundamentalForm = 0
    exact TauCeti.SmoothForm.eq_zero_of_finrank_lt (by norm_num [Complex.finrank_real_complex]) _
  have h := firstBettiNumber_eq_twice_irregularity hK
  have hg := curveGenus_eq_finrank_holomorphicCohomology B
  simpa only [hg] using h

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
