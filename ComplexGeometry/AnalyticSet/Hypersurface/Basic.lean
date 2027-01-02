module

import ComplexGeometry.AnalyticSet.AnalyticLoci
public import ComplexGeometry.AnalyticSet.Basic
public import Mathlib.Analysis.Analytic.Order
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Analytic hypersurfaces and their regular points

Use scalar equations for the underlying set. The order of a chosen
presentation at a point does not enter the definition of regularity.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A locally principal analytic subset with a nonzero defining germ
at every point. The empty set is allowed. -/
def IsAnalyticHypersurface (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) : Prop :=
  ∀ x : M, ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x ∧
    (∃ᶠ y in 𝓝 x, f y ≠ 0) ∧ ∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0

/-- The regular part of a hypersurface. A local equation of the support
has a simple zero on some holomorphic arc. -/
def hypersurfaceRegularLocus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) : Set M :=
  {x ∈ Z | ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x ∧
    (∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0) ∧ ∃ d : ℂ → M, d 0 = x ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 ∧ analyticOrderAt (f ∘ d) 0 = 1}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}

theorem IsAnalyticHypersurface.isAnalyticSubset (h : IsAnalyticHypersurface E Z) :
    IsAnalyticSubset E Z := by
  have hz : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨f, hf, _, he⟩ := h y
    have hne : f y ≠ 0 := by
      intro hf0
      exact hy (he.self_of_nhds.mpr hf0)
    filter_upwards [he, hf.continuousAt.eventually_ne hne] with z hz hzf
    exact fun hzZ ↦ hzf (hz.mp hzZ)
  apply isAnalyticSubset_of_local_zero (F := ℂ) hz
  intro y _
  obtain ⟨f, hf, _, he⟩ := h y
  exact ⟨f, hf, he⟩

theorem IsAnalyticHypersurface.exists_chart_equation (h : IsAnalyticHypersurface E Z)
    (hc : x ∈ (chartAt E c).source) :
    ∃ F : E → ℂ, AnalyticAt ℂ F (chartAt E c x) ∧
      (¬ F =ᶠ[𝓝 (chartAt E c x)] 0) ∧
      ∀ᶠ y in 𝓝 (chartAt E c x), (chartAt E c).symm y ∈ Z ↔ F y = 0 := by
  let e := chartAt E c
  have ht : e x ∈ e.target := e.map_source hc
  have hsymm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hc] using (e.continuousAt_symm ht).tendsto
  obtain ⟨f, hf, hfreq, he⟩ := h x
  refine ⟨f ∘ e.symm, (analyticAt_symm_chart_iff c hc).mpr hf, ?_, hsymm.eventually he⟩
  intro hzero
  have hchart := (e.continuousAt hc).tendsto.eventually hzero
  have hsource : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hc
  obtain ⟨y, hyne, hyzero, hys⟩ := (hfreq.and_eventually (hchart.and hsource)).exists
  apply hyne
  simpa only [Function.comp_apply, Pi.zero_apply, e.left_inv hys] using hyzero

end ComplexGeometry
