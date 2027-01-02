module

import ComplexGeometry.Sheaf.Period.Rational.PairIndependence
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Irregularity and pairs of periods in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X] [T2Space X]
  (ha : algebraicDimension E X = 0)

include ha

/-- The estimate uses just two independent rational classes and works
in every finite complex dimension. -/
theorem two_le_irregularity_of_algebraicDimension_zero (hb : 2 ≤ firstBettiNumber X) :
    2 ≤ finrank ℂ (holomorphicCohomology E X 1) := by
  have hr : 2 ≤ finrank ℚ (RationalCohomology X 1) := by
    rw [firstBettiNumber, bettiNumber_eq_finrank_rationalCohomology_compact E X 1] at hb
    exact_mod_cast hb
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hr
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  simpa only [Fintype.card_fin] using
    (linearIndependent_pair_rationalToHolomorphic ha hv).fintype_card_le_finrank

theorem firstBettiNumber_le_one_of_irregularity_le_one
    (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    firstBettiNumber X ≤ 1 := by
  by_contra! h
  have hr := two_le_irregularity_of_algebraicDimension_zero ha (Order.add_one_le_of_lt h)
  omega

/-- In irregularity two any independent rational pair already spans
the entire first holomorphic cohomology over the complex numbers. -/
theorem span_pair_rationalToHolomorphic (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v) :
    Submodule.span ℂ (range (rationalToHolomorphic E X 1 ∘ v)) = ⊤ := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  exact (linearIndependent_pair_rationalToHolomorphic ha hv).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, hq])

end ComplexGeometry
