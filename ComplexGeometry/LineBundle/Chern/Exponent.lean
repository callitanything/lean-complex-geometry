module

import ComplexGeometry.LineBundle.Chern.Comparison
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Topology.Compactness.Paracompact
import ComplexGeometry.LineBundle.Chern.Operations
import ComplexGeometry.Topology.Duality.FourManifold.IntegralTorsion

/-!
# A uniform topological exponent for line bundles when the second Betti number vanishes

The same exponent works for the underlying continuous line bundle of every
holomorphic line. These conclusions do not give holomorphic triviality.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Singular
open ANNS.AlgebraicTopology

universe v

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  {ι : Type v} (L : LineCocycle E M ι)

private theorem isContinuouslyTrivial_power_of_nsmul_firstChernLift (n : ℕ)
    (hn : n • L.firstChernLift = 0) : (L.power (n : ℤ)).IsContinuouslyTrivial := by
  apply (firstChern_eq_zero_iff _).mp
  rw [firstChern_power, natCast_zsmul, ← integralCohomologyEquiv_firstChernLift L,
    ← map_nsmul, hn, map_zero]

/-- One exponent for all line bundles, controlled by the torsion in first homology. -/
theorem isContinuouslyTrivial_power_card_torsion
    [Module.Finite ℤ (FirstHomology M)] (hb : bettiNumber M 2 = 0) :
    (L.power (Nat.card (Submodule.torsion ℤ (FirstHomology M)) : ℤ)).IsContinuouslyTrivial := by
  let _ : Finite (IntegralCohomology M 2) :=
    finite_integralCohomology_of_bettiNumber_eq_zero M 1 hb
  apply L.isContinuouslyTrivial_power_of_nsmul_firstChernLift
  rw [← card_integralCohomology_of_bettiNumber_eq_zero M 1 hb]
  exact card_nsmul_eq_zero'

theorem isContinuouslyTrivial_of_subsingleton_firstHomology
    [Subsingleton (FirstHomology M)] (hb : bettiNumber M 2 = 0) : L.IsContinuouslyTrivial := by
  let _ : Subsingleton (IntegralCohomology M 2) :=
    subsingleton_integralCohomology_of_bettiNumber_eq_zero M 1 hb
  apply (firstChern_eq_zero_iff L).mp
  rw [← integralCohomologyEquiv_firstChernLift L]
  have he : L.firstChernLift = 0 := Subsingleton.elim _ _
  rw [he, map_zero]

/-- No finite generation hypotheses are required on a compact complex manifold. -/
theorem exists_uniform_continuouslyTrivial_power
    (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    [CompactSpace M] (hb : bettiNumber M 2 = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ {ι : Type v} (L : LineCocycle E M ι), (L.power n).IsContinuouslyTrivial := by
  let _ : ParacompactSpace M := inferInstance
  let _ : Module.Finite ℤ (FirstHomology M) := moduleFinite_integralHomology_compact E M 1
  let _ : Finite (IntegralCohomology M 2) := finite_integralCohomology_of_bettiNumber_eq_zero M 1 hb
  refine ⟨Nat.card (IntegralCohomology M 2), Nat.card_pos, ?_⟩
  intro ι L
  exact L.isContinuouslyTrivial_power_of_nsmul_firstChernLift _ (by exact card_nsmul_eq_zero')

end ComplexGeometry.LineCocycle
