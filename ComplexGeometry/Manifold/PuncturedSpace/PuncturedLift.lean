module

import ComplexGeometry.Topology.Map.Finite.FiniteFiberLimit
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
import ComplexGeometry.Curve.Chart.CurveParameter

/-!
# Limits on punctured neighborhoods in a complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {A B X : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] {a : A}

/-- Connected sets form a basis for the punctured neighborhood filter. -/
theorem exists_preconnected_punctured (a : A) (U : Set A) (hu : U ∈ 𝓝[≠] a) :
    ∃ V ∈ 𝓝[≠] a, V ⊆ U ∧ IsPreconnected V := by
  let e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source ℂ a
  obtain ⟨W,hw,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z - e a) (e a) := analyticAt_id.sub analyticAt_const
  have hn : ¬ (fun z : ℂ ↦ z - e a) =ᶠ[𝓝 (e a)] 0 := by
    intro he
    have ho := analyticOrderAt_congr he
    rw [analyticOrderAt_id_sub_const_self,analyticOrderAt_zero] at ho
    simp at ho
  have he : ∀ᶠ y in 𝓝 a, y ∈ ({a} : Set A)ᶜ ↔ e y - e a ≠ 0 := by
    filter_upwards [e.open_source.mem_nhds ha] with y hy
    exact (curveParameter_eq_zero_iff hy).not.symm
  obtain ⟨V,hV,hv,hVW,hc⟩ := exists_pathConnected_trace_analytic e ha hf hn he hw
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff,Subtype.image_preimage_val] at hc
  exact ⟨{a}ᶜ ∩ V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hv)),
    fun _ h ↦ hs ⟨hVW h.2,h.1⟩,hc.isConnected.isPreconnected⟩

variable [TopologicalSpace X] [TopologicalSpace B] [T2Space B] {x : X}
  {i : B → X} {u : A → B}

theorem exists_punctured_limit_of_finite_fiber (hi : IsProperMap i)
    (hf : (i ⁻¹' {x}).Finite) (hc : ∀ᶠ z in 𝓝[≠] a, ContinuousAt u z)
    (h : Tendsto (i ∘ u) (𝓝[≠] a) (𝓝 x)) :
    ∃ b, i b = x ∧ Tendsto u (𝓝[≠] a) (𝓝 b) := by
  have : (𝓝[≠] a).NeBot := nhdsNE_neBot_curve a
  exact exists_tendsto_of_finite_fiber hi hf (exists_preconnected_punctured a) hc h

end ComplexGeometry
