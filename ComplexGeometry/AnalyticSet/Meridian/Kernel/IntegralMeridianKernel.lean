module

import ComplexGeometry.AnalyticSet.Meridian.Kernel.Filling
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Integral meridians of a compact irreducible hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ConnectedSpace M] {Z : Set M} {V : Opens M}

theorem IsAnalyticHypersurface.exists_integralMeridian_ker
    (h : IsAnalyticHypersurface E Z) (hv : ∀ x, x ∈ V ↔ x ∉ Z)
    (hk : IsCompact Z) (hi : IsIrreducibleAnalyticSubset E Z) :
    ∃ u ∈ componentMeridians E Z V Z,
      (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).ker =
        AddSubgroup.closure {u} ∧
      componentMeridians E Z V Z ⊆
        ((FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).ker :
          Set (FirstHomology V)) := by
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
  refine ⟨u i, hu i, ?_, ?_⟩
  · rw [hker, hrange]
  · have hz : (V : Set M)ᶜ = Z := by
      ext x
      change x ∉ V ↔ x ∈ Z
      constructor
      · intro hx
        by_contra hz
        exact hx ((hv x).mpr hz)
      · intro hx hxV
        exact (hv x).mp hxV hx
    have ha : IsAnalyticSubset E ((V : Set M)ᶜ) := by
      rw [hz]
      exact h.isAnalyticSubset
    rw [ha.isAnalyticComplement.ker_firstHomology_map_eq_closure_fillingMeridians
      (h.nonempty_complement hv)]
    intro v hv'
    obtain ⟨d, hd, hz, ht, j, hj, hju⟩ := hv'
    apply AddSubgroup.subset_closure
    exact ⟨d, hd, (fun hdV ↦ (hv (d 0)).mp hdV hz), j, hj, hju⟩

end ComplexGeometry
