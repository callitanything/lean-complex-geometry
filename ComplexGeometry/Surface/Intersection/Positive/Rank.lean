module

public import ComplexGeometry.Surface.Metric.SelfDual.ClosedForm
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing

/-!
# The rank comparison with de Rham cohomology
-/

@[expose] public noncomputable section

open ComplexGeometry TauCeti Module
open scoped Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Betti
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "J" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false

theorem deRham_rank (_h : finrank ℂ E = 2) :
    finrank ℝ (deRhamCohomology J M 2) = finrank ℤ (IntegralHomology M 2) :=
  finrank_deRhamCohomology E M 2

end ComplexGeometry.SurfaceAnalysis.Betti
