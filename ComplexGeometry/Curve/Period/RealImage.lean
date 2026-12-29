module

public import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Sheaf.Comparison.Real.PeriodDimension
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso

/-!
# Real cohomology maps onto the first cohomology of the structure sheaf of a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
theorem curveGenus_eq_finrank_holomorphicCohomology :
    curveGenus B = finrank ℂ (holomorphicCohomology ℂ B 1) :=
  (moduleCohomologyEquiv 1 (LineCocycle.trivialModuleIso ℂ B)).finrank_eq

theorem realPeriodImage_eq_top_curve :
    realPeriodImage ℂ B 1 = ⊤ := by
  let : FiniteDimensional ℂ (holomorphicCohomology ℂ B 1) :=
    (isCoherent_structureSheaf (E := ℂ) (M := B)).finiteDimensional_cohomology 1
  apply Submodule.eq_top_of_finrank_eq
  have he := finrank_realPeriodImage_one ℂ B
  rw [firstBettiNumber_eq_two_mul_curveGenus,curveGenus_eq_finrank_holomorphicCohomology] at he
  rw [finrank_real_of_complex]
  exact ENat.natCast_inj.mp he

end ComplexGeometry
