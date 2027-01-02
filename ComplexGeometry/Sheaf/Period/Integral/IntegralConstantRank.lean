module

import ComplexGeometry.Topology.Betti.IntegerCharactersRank
import ComplexGeometry.Manifold.Topology.CompactHomology
public import ANNS.ChapterII.TopologicalComparisonCochains
public import ComplexGeometry.Topology.Betti.Basic
import ANNS.ChapterII.SingularEdgeSpaces
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Rank two for the first cohomology of the constant integral sheaf
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

include E in
theorem nonempty_constantCohomology_int_prod_of_betti_two (h : bettiNumber M 1 = 2) :
    Nonempty (Hs (GX (TopCat.of M) ℤ) 1 ≃+ (ℤ × ℤ)) := by
  let : Module.Finite ℤ (IntegralHomology M 1) := moduleFinite_integralHomology_compact E M 1
  obtain ⟨q⟩ := nonempty_singularCohomology_int_prod_of_betti_two M h
  exact ⟨(SingularEdge.sheaf (X := TopCat.of M) (locallyContractible_of_real_model E M) ℤ 1).trans q⟩

end ComplexGeometry
