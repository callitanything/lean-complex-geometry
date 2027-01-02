module

import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Analysis.Hypersurface.Reduced.ChangeOfEquations
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
public import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedEquations
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermProducts
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Reduced factorizations on complex manifolds

Compute analytic germs in the chart at the point of interest. A
factorization obtained in any other chart containing that point
transports to this chart with the same equations and weights.
-/

@[expose] public section

open Filter Set IsManifold SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J]
  {x c : M} {f g : M → ℂ} {s : J → M → ℂ} {m a : J → ℕ}

/-- Simultaneous reduced equations in local coordinates. -/
def HasReducedPairAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M J : Type*} [TopologicalSpace M] [ChartedSpace E M] [Fintype J]
    (f g : M → ℂ) (s : J → M → ℂ) (m a : J → ℕ) (x : M) : Prop :=
  let e := chartAt E x
  ReducedEquationsAt (f ∘ e.symm) (g ∘ e.symm) (fun i ↦ s i ∘ e.symm) m a (e x)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem locallyAssociatedAt_iff_chart (hc : x ∈ (chartAt E c).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt E c).symm) (chartAt E c x))
    (hg : AnalyticAt ℂ (g ∘ (chartAt E c).symm) (chartAt E c x)) :
    LocallyAssociatedAt E f g x ↔ Associated (ofAnalyticAt _ hf) (ofAnalyticAt _ hg) := by
  let e := chartAt E c
  have ht : e x ∈ e.target := e.map_source hc
  have htend : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hc] using (e.continuousAt_symm ht).tendsto
  rw [associated_germ_iff hf hg]
  constructor
  · rintro ⟨u, hu, hun, he⟩
    refine ⟨u ∘ e.symm, (analyticAt_symm_chart_iff c hc).mpr hu, ?_, ?_⟩
    · change u (e.symm (e x)) ≠ 0
      simpa only [e.left_inv hc] using hun
    · exact htend.eventually he
  · rintro ⟨v, hv, hvn, he⟩
    refine ⟨v ∘ e, ?_, ?_, ?_⟩
    · apply (analyticAt_symm_chart_iff c hc).mp
      apply hv.congr
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      change v z = v (e (e.symm z))
      rw [e.right_inv hz]
    · exact hvn
    · have hpre := (e.continuousAt hc).tendsto.eventually he
      filter_upwards [hpre, e.open_source.mem_nhds hc] with z hz hzs
      change g (e.symm (e z)) = v (e z) * f (e.symm (e z)) at hz
      simpa only [Function.comp_def, e.left_inv hzs] using hz

theorem HasReducedPairAt.of_chart (hc : x ∈ (chartAt E c).source)
    (h : ReducedEquationsAt (f ∘ (chartAt E c).symm) (g ∘ (chartAt E c).symm)
      (fun i ↦ s i ∘ (chartAt E c).symm) m a (chartAt E c x)) :
    HasReducedPairAt E f g s m a x := by
  let e := chartAt E x
  let d := chartAt E c
  have hx : x ∈ e.source := mem_chart_source E x
  have hφ : AnalyticAt ℂ (d ∘ e.symm) (e x) := analyticAt_change_chart hx hc
  have hψ : AnalyticAt ℂ (e ∘ d.symm) (d x) := analyticAt_change_chart hc hx
  have hxy : (d ∘ e.symm) (e x) = d x := by simp [e.left_inv hx]
  have hφpre : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ d.source := by
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
    exact ht.eventually (d.open_source.mem_nhds hc)
  have hψpre : ∀ᶠ z in 𝓝 (d x), d.symm z ∈ e.source := by
    have ht : Tendsto d.symm (𝓝 (d x)) (𝓝 x) := by
      simpa only [d.left_inv hc] using (d.continuousAt_symm (d.map_source hc)).tendsto
    exact ht.eventually (e.open_source.mem_nhds hx)
  have hl : ∀ᶠ z in 𝓝 (e x), (e ∘ d.symm) ((d ∘ e.symm) z) = z := by
    filter_upwards [hφpre, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt
    simp only [Function.comp_def, d.left_inv hz, e.right_inv hzt]
  have hr : ∀ᶠ z in 𝓝 (d x), (d ∘ e.symm) ((e ∘ d.symm) z) = z := by
    filter_upwards [hψpre, d.open_target.mem_nhds (d.map_source hc)] with z hz hzt
    simp only [Function.comp_def, e.left_inv hz, d.right_inv hzt]
  have hh := h.comp hφ hψ hxy hl hr
  have heq (k : M → ℂ) : ((k ∘ d.symm) ∘ (d ∘ e.symm)) =ᶠ[𝓝 (e x)] (k ∘ e.symm) := by
    filter_upwards [hφpre] with z hz
    simp only [Function.comp_def, d.left_inv hz]
  exact hh.congr (heq f) (heq g) (fun i ↦ heq (s i))

theorem HasReducedPairAt.regular (h : HasReducedPairAt E f g s m a x) (i : J) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (s i) x := by
  exact (analyticAt_symm_chart_iff x (mem_chart_source E x)).mp (h.equations i)

end ComplexGeometry
