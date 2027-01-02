module

public import ComplexGeometry.Curve.Germ.CurvePole
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Signed orders in a local parameter on a smooth curve

The value at the center is immaterial. The nonvanishing condition
on the holomorphic factor gives the exact order, including at poles.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {f g : B → ℂ} {b : B} {d : ℤ}

theorem curveMeromorphicOrderAt_eq_iff :
    CurveMeromorphicAt f b ∧ curveMeromorphicOrderAt f b = (d : WithTop ℤ) ↔
      ∃ u : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u b ∧ u b ≠ 0 ∧
        ∀ᶠ y in 𝓝[≠] b, f y = curveParameter b y ^ d * u y := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  have ht : e b ∈ e.target := e.map_source hb
  have hsource : ∀ᶠ x in 𝓝 b, x ∈ e.source := e.open_source.mem_nhds hb
  have htarget : ∀ᶠ z in 𝓝 (e b), z ∈ e.target := e.open_target.mem_nhds ht
  have he : Tendsto e (𝓝[≠] b) (𝓝[≠] (e b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(e.continuousAt hb).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hsource.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne
    exact fun h ↦ hne (e.injOn hx hb h)
  have hi : Tendsto e.symm (𝓝[≠] (e b)) (𝓝[≠] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Tendsto e.symm (𝓝[≠] (e b)) (𝓝 (e.symm (e b))) :=
      (e.continuousAt_symm ht).tendsto.mono_left nhdsWithin_le_nhds
    rw [e.left_inv hb] at hc
    refine ⟨hc, ?_⟩
    filter_upwards [htarget.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
    exact fun h ↦ hne (e.symm.injOn hz ht (by simpa [e.left_inv hb] using h))
  constructor
  · rintro ⟨hf, hord⟩
    change MeromorphicAt (f ∘ e.symm) (e b) at hf
    change meromorphicOrderAt (f ∘ e.symm) (e b) = (d : WithTop ℤ) at hord
    obtain ⟨G, hG, hGne, hGe⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hord
    refine ⟨G ∘ e, hG.contDiffAt.contMDiffAt.comp b
      (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb), ?_, ?_⟩
    · simpa using hGne
    · have hh := he.eventually hGe
      filter_upwards [hh, hsource.filter_mono nhdsWithin_le_nhds] with x hx hxs
      simpa [curveParameter, e, e.left_inv hxs, smul_eq_mul] using hx
  · rintro ⟨u, hu, hun, hue⟩
    have hG : AnalyticAt ℂ (u ∘ e.symm) (e b) :=
      (analyticAt_symm_curveChart_iff b hb).mpr hu
    have hGne : (u ∘ e.symm) (e b) ≠ 0 := by simpa [e.left_inv hb] using hun
    have hh := hi.eventually hue
    have hEq : (f ∘ e.symm) =ᶠ[𝓝[≠] (e b)]
        (fun z ↦ (z - e b) ^ d * (u ∘ e.symm) z) := by
      filter_upwards [hh, htarget.filter_mono nhdsWithin_le_nhds] with z hz hzt
      simpa [curveParameter, e, e.right_inv hzt] using hz
    have hmodel : MeromorphicAt (fun z : ℂ ↦ (z - e b) ^ d * (u ∘ e.symm) z) (e b) := by
      exact (by fun_prop : MeromorphicAt (fun z : ℂ ↦ (z - e b) ^ d) (e b)).mul hG.meromorphicAt
    have hf : MeromorphicAt (f ∘ e.symm) (e b) := hmodel.congr hEq.symm
    refine ⟨hf, ?_⟩
    exact (meromorphicOrderAt_eq_int_iff hf).mpr ⟨u ∘ e.symm, hG, hGne, by
      filter_upwards [hEq] with z hz
      simpa only [smul_eq_mul] using hz⟩

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem curveMeromorphicOrderAt_mul (hf : CurveMeromorphicAt f b)
    (hg : CurveMeromorphicAt g b) :
    CurveMeromorphicAt (f * g) b ∧
      curveMeromorphicOrderAt (f * g) b = curveMeromorphicOrderAt f b + curveMeromorphicOrderAt g b := by
  change MeromorphicAt (f ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) at hf
  change MeromorphicAt (g ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) at hg
  constructor
  · exact hf.mul hg
  · exact meromorphicOrderAt_mul hf hg

end ComplexGeometry
