module

import ComplexGeometry.Curve.Germ.CurveDivisibility
import Mathlib.Analysis.Complex.OpenMapping
public import ComplexGeometry.Curve.Chart.CurveParameter
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The punctured image of a nonconstant holomorphic arc in a curve

At a ramification point the image filter of punctured neighborhoods
still equals the full filter of punctured neighborhoods downstairs.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {b : B} {φ : ℂ → B}

theorem map_nhdsNE_of_curveParameter (hφ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ φ 0)
    (h0 : φ 0 = b) (hn : ¬ (curveParameter b ∘ φ) =ᶠ[𝓝 0] 0) :
    Filter.map φ (𝓝[≠] 0) = 𝓝[≠] b := by
  let d := chartAt ℂ b
  have hb : b ∈ d.source := mem_chart_source ℂ b
  have ht : d b ∈ d.target := d.map_source hb
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b ∘ φ) 0 :=
    (contMDiffAt_curveParameter b).comp_of_eq hφ h0
  have htop : curveOrderAt (curveParameter b ∘ φ) (0 : ℂ) ≠ ⊤ := by
    intro h
    apply hn
    exact curveOrderAt_eq_top.mp h
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z ≠ b := by
    filter_upwards [eventually_ne_zero_of_curveOrderAt_ne_top hc htop] with z hz hzb
    apply hz
    simp [hzb]
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (d ∘ φ) 0 := by
    apply (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb).comp_of_eq hφ h0
  have han : AnalyticAt ℂ (d ∘ φ) 0 := by
    have hdiff : ContDiffAt ℂ 1 (d ∘ φ) 0 := hd.contDiffAt.of_le (by simp)
    obtain ⟨V, hV, hdiffV⟩ := hdiff.contDiffOn le_rfl (by simp)
    exact (hdiffV.differentiableOn (by simp)).analyticAt hV
  have hopen : 𝓝 b ≤ map φ (𝓝 (0 : ℂ)) := by
    rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
    · exfalso
      apply hn
      filter_upwards [hconst] with z hz
      change d (φ z) = d (φ 0) at hz
      change d (φ z) - d b = 0
      rw [hz, h0, sub_self]
    · change 𝓝 (d (φ 0)) ≤ map (d ∘ φ) (𝓝 (0 : ℂ)) at hopen
      rw [h0] at hopen
      have hm := map_mono (m := d.symm) hopen
      have hdmap : map d.symm (𝓝 (d b)) = 𝓝 b := by
        simpa only [d.left_inv hb] using d.symm.map_nhds_eq ht
      rw [hdmap, map_map] at hm
      have heq : d.symm ∘ (d ∘ φ) =ᶠ[𝓝 (0 : ℂ)] φ := by
        have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), φ z ∈ d.source := by
          have hb' : φ 0 ∈ d.source := h0.symm ▸ hb
          exact hφ.continuousAt.tendsto.eventually (d.open_source.mem_nhds hb')
        filter_upwards [hnear] with z hz
        exact d.left_inv hz
      rwa [map_congr heq] at hm
  have hmap : map φ (𝓝 (0 : ℂ)) = 𝓝 b := by
    apply le_antisymm _ hopen
    change Tendsto φ (𝓝 (0 : ℂ)) (𝓝 b)
    rw [← h0]
    exact hφ.continuousAt
  have hwithin : 𝓝[≠] (0 : ℂ) = 𝓝[φ ⁻¹' {b}ᶜ] (0 : ℂ) := by
    apply le_antisymm
    · apply le_inf nhdsWithin_le_nhds
      exact le_principal_iff.mpr hne
    · apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      filter_upwards [self_mem_nhdsWithin] with z hz
      change φ z ≠ b at hz
      change z ≠ 0
      intro hz0
      subst z
      exact hz h0
  rw [hwithin, nhdsWithin, map_inf_principal_preimage, hmap, ← nhdsWithin]

end ComplexGeometry
