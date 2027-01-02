module

import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Spanning by rational classes for maximal first Betti number
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [PreconnectedSpace M] [T2Space M]
  [FiniteDimensional ℂ E]

variable (E M)

variable (h : (↑(2 * Module.finrank ℂ (holomorphicCohomology E M 1)) : ℕ∞) ≤ bettiNumber M 1)

include h in
theorem span_rationalToHolomorphic_eq_top :
    Submodule.span ℂ (Set.range (rationalToHolomorphic E M 1)) = ⊤ := by
  classical
  let : FiniteDimensional ℂ (holomorphicCohomology E M 1) :=
    (isCoherent_structureSheaf (E := E) (M := M)).finiteDimensional_cohomology 1
  let K := Submodule.span ℂ (Set.range (rationalToHolomorphic E M 1))
  let v := Module.finBasis ℂ K
  have hv : Submodule.span ℂ (Set.range (fun i ↦ (v i : holomorphicCohomology E M 1))) = K := by
    have he := congrArg (Submodule.map K.subtype) v.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      ← Set.range_comp'] at he
    exact he
  have hm (x : RationalCohomology M 1) : rationalToHolomorphic E M 1 x ∈
      Submodule.span ℂ (Set.range (fun i ↦ (v i : holomorphicCohomology E M 1))) := by
    rw [hv]
    exact Submodule.subset_span ⟨x, rfl⟩
  have hn := firstBetti_le_twice_card_of_span E M (fun i ↦ (v i : holomorphicCohomology E M 1)) hm
  simp only [Fintype.card_fin] at hn
  have hle : 2 * Module.finrank ℂ (holomorphicCohomology E M 1) ≤ 2 * Module.finrank ℂ K := by
    exact_mod_cast h.trans hn
  change K = ⊤
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le K) (by omega)

end ComplexGeometry
