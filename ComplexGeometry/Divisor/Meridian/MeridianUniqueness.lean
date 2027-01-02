module

import ComplexGeometry.Divisor.Meridian.TransverseKernel
import ComplexGeometry.Algebra.LinearMap.DiagonalGenerators
import ComplexGeometry.Divisor.Meridian.TransversePeriods
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
import ComplexGeometry.AnalyticSet.Meridian.Kernel.Filling

/-!
# Positive transverse meridians on a single component are homologous

The logarithmic periods distinguish elements of the kernel, since
each component has a nonzero diagonal period. No vanishing of ambient
first homology is needed.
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
  [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0)

include hv hn hc hd hb

theorem subsingleton_transverseMeridians (i : J) :
    (transverseMeridians L s V i).Subsingleton := by
  classical
  obtain ⟨v, hvmer, hker⟩ := exists_transverseMeridians_ker hv hn hc hd
  obtain ⟨n, hnpos, c, ⟨a⟩⟩ := exists_logClasses_of_bettiNumber_eq_zero hb
    (fun x hx ↦ (hv x).mp hx)
  have hfill (j : J) {z : FirstHomology V} (hz : z ∈ transverseMeridians L s V j) :
      z ∈ AddSubgroup.closure (Set.range v) := by
    rw [← hker, (isAnalyticComplement_nonzero_family hv).ker_firstHomology_map_eq_closure_fillingMeridians hn]
    exact AddSubgroup.subset_closure (transverseMeridians_subset_fillingMeridians
      (fun x hx ↦ (hv x).mp hx) j hz)
  intro x hx y hy
  refine eq_of_diagonal_evaluations v (fun j ↦ (a j).periods)
    ?_ ?_ (hfill i hx) (hfill i hy) ?_
  · intro j
    change (a j).periods (v j) ≠ 0
    rw [periods_transverseMeridian a (hvmer j)]
    exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hnpos))
  · intro j k hjk
    change (a j).periods (v k) = 0
    exact periods_transverseMeridian_of_ne a (hvmer k) hjk
  · intro j
    change (a j).periods x = (a j).periods y
    by_cases hji : j = i
    · subst j
      rw [periods_transverseMeridian a hx, periods_transverseMeridian a hy]
    · rw [periods_transverseMeridian_of_ne a hx hji,
        periods_transverseMeridian_of_ne a hy hji]

end ComplexGeometry.LineCocycle
