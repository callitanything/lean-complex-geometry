module

import ComplexGeometry.Sheaf.Comparison.Real.CharacterSpan
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# The real dimension and codimension of the period image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [PreconnectedSpace X]

/-- The real period image has dimension equal to the first Betti number. -/
theorem finrank_realPeriodImage_one :
    (finrank ℝ (realPeriodImage E X 1) : ℕ∞) = firstBettiNumber X := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  have := moduleFinite_integralHomology_compact E X 1
  let n := finrank ℤ (IntegralHomology X 1)
  have h : firstBettiNumber X = (n : ℕ∞) :=
    bettiNumber_eq_of_equiv_finite X (AddEquiv.refl (IntegralHomology X 1))
  rw [h]
  apply congrArg Nat.cast
  apply le_antisymm
  · obtain ⟨u,hu⟩ := exists_spanning_realPeriods E X
    have hle := (Submodule.finrank_mono hu).trans (finrank_range_le_card u)
    simpa using hle
  · obtain ⟨u,hu⟩ := exists_independent_integral_periods E h.ge
    have hs : Submodule.span ℝ (range (fun i ↦ integralHolomorphicClass E X 1 (u i))) ≤
        realPeriodImage E X 1 := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact integralHolomorphicClass_mem_realPeriodImage E X 1 _
    have hle := Submodule.finrank_mono hs
    rwa [finrank_span_eq_card hu,Fintype.card_fin] at hle

theorem firstBettiNumber_add_realPeriodCodimension :
    firstBettiNumber X + (finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) : ℕ∞) =
      ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  rw [← finrank_realPeriodImage_one E X,add_comm,← Nat.cast_add,
    Submodule.finrank_quotient_add_finrank,finrank_real_of_complex]

end ComplexGeometry
