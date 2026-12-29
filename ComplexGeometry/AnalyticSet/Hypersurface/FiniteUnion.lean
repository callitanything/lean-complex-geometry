module

public import ComplexGeometry.AnalyticSet.Hypersurface.Basic

/-!
# Unions of analytic hypersurfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  {S T : Set M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem IsAnalyticHypersurface.dense_complement (h : IsAnalyticHypersurface E S) :
    Dense Sᶜ := by
  intro x
  obtain ⟨f,_,hf,he⟩ := h x
  apply mem_closure_iff_frequently.mpr
  exact (hf.and_eventually he).mono fun y hy ↦ mt hy.2.mp hy.1

theorem IsAnalyticHypersurface.union (h : IsAnalyticHypersurface E S)
    (k : IsAnalyticHypersurface E T) : IsAnalyticHypersurface E (S ∪ T) := by
  have hd := h.dense_complement.inter_of_isOpen_left
    k.dense_complement (isOpen_compl_iff.mpr h.isAnalyticSubset.isClosed)
  intro x
  obtain ⟨f,hf,_,he⟩ := h x
  obtain ⟨g,hg,_,he'⟩ := k x
  refine ⟨fun y ↦ f y * g y,hf.mul hg,?_,?_⟩
  · apply ((mem_closure_iff_frequently.mp (hd x)).and_eventually (he.and he')).mono
    rintro y ⟨⟨hs,ht⟩,h₁,h₂⟩
    exact mul_ne_zero (mt h₁.mpr hs) (mt h₂.mpr ht)
  · filter_upwards [he,he'] with y hf' hg'
    rw [mem_union,hf',hg',mul_eq_zero]

end ComplexGeometry
