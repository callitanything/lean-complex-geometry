module

import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents

/-!
# Testing each component on a transverse arc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {H Z : Set M}
  {S : Set M} {c : ℂ → M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem IsTransverseArc.eventually_notMem (h : IsTransverseArc E Z c) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z ∉ Z := by
  obtain ⟨hc, f, hf, hs, ho⟩ := h
  have hcomp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f ∘ c) 0 := hf.comp 0 hc
  have hn : curveOrderAt (f ∘ c) 0 ≠ ⊤ := by
    rw [curveOrderAt_model, ho]
    exact ENat.natCast_ne_top 1
  filter_upwards [(hc.continuousAt.eventually hs).filter_mono nhdsWithin_le_nhds,
    eventually_ne_zero_of_curveOrderAt_ne_top hcomp hn] with z hz hne
  exact fun hZ ↦ hne (hz.mp hZ)

theorem IsAnalyticHypersurface.exists_transverseArc_component
    (h : IsAnalyticHypersurface E Z) (hs : S ∈ analyticComponents E Z) :
    ∃ d : ℂ → M, d 0 ∈ S ∧ IsTransverseArc E Z d := by
  rw [h.analyticComponents_eq] at hs
  obtain ⟨T, ht, rfl⟩ := hs
  obtain ⟨x, hx⟩ := (connected_of_mem_regularComponents ht).nonempty
  have hxR : x ∈ hypersurfaceRegularLocus E Z := by
    obtain ⟨y, hy, rfl⟩ := ht
    exact connectedComponentIn_subset _ _ hx
  obtain ⟨d, hd, htrans⟩ := mem_regularLocus_iff_exists_transverseArc.mp hxR
  exact ⟨d, hd.symm ▸ subset_closure hx, htrans⟩

end ComplexGeometry
