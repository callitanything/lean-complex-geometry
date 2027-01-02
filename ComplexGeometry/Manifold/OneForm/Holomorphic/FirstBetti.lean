module

import ComplexGeometry.Manifold.OneForm.Holomorphic.RelationForms
import ComplexGeometry.Algebra.LinearMap.RelationRank
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# The first Betti number from period relations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [T2Space X] [CompactSpace X]

/-- Each independent complex relation gives one independent holomorphic
differential, whether the associated period subgroup is discrete or dense. -/
theorem exists_independent_oneForms_of_firstBettiNumber_ge {n : ℕ}
    (hb : ((finrank ℂ (holomorphicCohomology E X 1) + n : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ α : Fin n → holomorphicOneForms E X, LinearIndependent ℂ α := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  obtain ⟨u,hu⟩ := exists_independent_integral_periods E hb
  obtain ⟨w,hw,h⟩ := exists_independent_relations (K := ℂ)
    (fun i ↦ integralHolomorphicClass E X 1 (u i)) (n := n) (by simp)
  exact exists_independent_oneForms_of_period_relations u hu w hw h

variable (E X) in
theorem firstBettiNumber_le_irregularity_add_oneForms
    [FiniteDimensional ℂ (holomorphicOneForms E X)] :
    firstBettiNumber X ≤ ((finrank ℂ (holomorphicCohomology E X 1) +
      finrank ℂ (holomorphicOneForms E X) : ℕ) : ℕ∞) := by
  by_contra! h
  let r := finrank ℂ (holomorphicOneForms E X)
  have hb : ((finrank ℂ (holomorphicCohomology E X 1) + (r + 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X := by
    rw [← add_assoc,Nat.cast_add,Nat.cast_one]
    exact Order.add_one_le_of_lt h
  obtain ⟨α,hα⟩ := exists_independent_oneForms_of_firstBettiNumber_ge hb
  have hh := hα.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact Nat.not_succ_le_self r hh

end ComplexGeometry
