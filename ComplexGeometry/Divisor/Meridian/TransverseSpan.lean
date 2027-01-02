module

import ComplexGeometry.Divisor.Meridian.TransverseKernel
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
import ComplexGeometry.Topology.Cohomology.Rational.RationalKernel

/-!
# Spanning the homology of a complement by integral meridians

Pass from the integral kernel to rational homology by flat base change.
Trivial integral first homology of the ambient manifold gives the
corresponding integral statement.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [Finite J]
  [PreconnectedSpace M]
  (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
  (hn : (V : Set M).Nonempty)
  (hc : ∀ i, IsConnected (transverseLocus L s i))
  (hd : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus L s i))

include hv hn hc hd

theorem exists_transverseMeridians_span_rational (hb : firstBettiNumber M = 0) :
    ∃ u : J → FirstHomology V, (∀ i, u i ∈ transverseMeridians L s V i) ∧
      Submodule.span ℚ (Set.range fun i ↦ IntegralHomology.toRational V 1 (u i)) = ⊤ := by
  obtain ⟨u, hu, hker⟩ := exists_transverseMeridians_ker hv hn hc hd
  refine ⟨u, hu, ?_⟩
  have hspan := RationalHomology.span_eq_top_of_bettiNumber_eq_zero
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1 hb hker
  simpa only [Set.range_comp'] using hspan

theorem exists_transverseMeridians_span [Subsingleton (FirstHomology M)] :
    ∃ u : J → FirstHomology V, (∀ i, u i ∈ transverseMeridians L s V i) ∧
      Submodule.span ℤ (Set.range u) = ⊤ := by
  obtain ⟨u, hu, hker⟩ := exists_transverseMeridians_ker hv hn hc hd
  refine ⟨u, hu, top_le_iff.mp ?_⟩
  intro z _
  have hz : z ∈ AddSubgroup.closure (Set.range u) := by
    rw [← hker]
    change FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) z = 0
    exact Subsingleton.elim _ _
  exact ((AddSubgroup.closure_le (Submodule.span ℤ (Set.range u)).toAddSubgroup).mpr
    Submodule.subset_span) hz

end ComplexGeometry.LineCocycle
