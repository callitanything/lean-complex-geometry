module

import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceKernel
import ComplexGeometry.Topology.Cohomology.Rational.RationalKernel
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# A single meridian for a compact irreducible hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ConnectedSpace M] {Z : Set M} {V : Opens M}

theorem IsAnalyticHypersurface.exists_meridian_ker_of_irreducible
    (h : IsAnalyticHypersurface E Z) (hv : ∀ x, x ∈ V ↔ x ∉ Z)
    (hk : IsCompact Z) (hi : IsIrreducibleAnalyticSubset E Z) :
    ∃ u ∈ componentMeridians E Z V Z,
      LinearMap.ker (RationalHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1) =
        Submodule.span ℚ {IntegralHomology.toRational V 1 u} := by
  classical
  have hZ : Z ∈ analyticComponents E Z := by
    refine ⟨⟨hi, Subset.rfl⟩, ?_⟩
    intro T hT hZT
    exact hT.2
  let i : analyticComponents E Z := ⟨Z, hZ⟩
  have hsingle : ∀ j : analyticComponents E Z, j = i := by
    intro j
    apply Subtype.ext
    have hj := j.property
    exact Subset.antisymm hj.1.2 (hj.2 ⟨hi, Subset.rfl⟩ hj.1.2)
  obtain ⟨u, hu, hker⟩ := h.exists_componentMeridians_ker hv hk
  have hrange : Set.range u = {u i} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      simp only [hsingle j, Set.mem_singleton_iff]
    · intro hx
      have hx' : x = u i := Set.mem_singleton_iff.mp hx
      exact hx' ▸ ⟨i, rfl⟩
  refine ⟨u i, hu i, ?_⟩
  have hk' : (IntegralHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1).toAddMonoidHom.ker =
      AddSubgroup.closure {u i} := by
    change (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).ker = _
    rw [hker, hrange]
  simpa using RationalHomology.ker_map_eq_span
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1 hk'

end ComplexGeometry
