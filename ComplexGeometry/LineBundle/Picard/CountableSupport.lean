module

import ComplexGeometry.Divisor.Factorization.ComponentProduct
public import ComplexGeometry.Curve.Divisor.Section.EffectiveSupport
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents

/-!
# Countability of line classes with a prescribed compact support
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {H Z : Set M}
  [PreconnectedSpace M]

theorem IsAnalyticHypersurface.countable_effectiveOn_of_finite
    (h : IsAnalyticHypersurface E Z) (hf : (analyticComponents E Z).Finite) :
    (PicardGroup.effectiveOn E Z).Countable := by
  classical
  let I := ↥(analyticComponents E Z)
  let : Fintype I := hf.fintype
  choose A v hv using fun i : I ↦ (h.component i.property).exists_reduced_section
  choose c hx hc using fun i : I ↦ h.exists_transverseArc_component i.property
  let F : (I → ℕ) → PicardGroup E M := fun n ↦ ∏ i, (A i).picardClass ^ n i
  have hcount : (Set.range F).Countable := Set.countable_range F
  apply hcount.mono
  rintro _ ⟨ι, L, s, hs, hsZ, rfl⟩
  refine ⟨fun i ↦ (L.orderAlong s (c i)).toNat, ?_⟩
  exact (L.picardClass_eq_prod_orderAlong h hsZ c hc hx A v hv hs).symm

theorem IsAnalyticHypersurface.countable_effectiveOn
    (h : IsAnalyticHypersurface E Z) (hk : IsCompact Z) :
    (PicardGroup.effectiveOn E Z).Countable := by
  exact h.countable_effectiveOn_of_finite (h.finite_analyticComponents hk)

end ComplexGeometry
