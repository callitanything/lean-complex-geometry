module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Pole bounds in a coordinate on a smooth curve

The value at a pole is immaterial. A negative allowance prescribes a
zero. The order bound is tested by holomorphic extendibility after
multiplication by the corresponding power of a local parameter.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {f : B → ℂ} {b : B} {d : ℤ}

def CurveMeromorphicAt (f : B → ℂ) (b : B) : Prop :=
  MeromorphicAt (f ∘ (chartAt ℂ b).symm) (chartAt ℂ b b)

def curveMeromorphicOrderAt (f : B → ℂ) (b : B) : WithTop ℤ :=
  meromorphicOrderAt (f ∘ (chartAt ℂ b).symm) (chartAt ℂ b b)

theorem curveMeromorphicAt_of_contMDiffAt (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    CurveMeromorphicAt f b := by
  exact ((analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mpr h).meromorphicAt

theorem curveMeromorphicOrderAt_of_contMDiffAt (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    curveMeromorphicOrderAt f b = (curveOrderAt f b).map (↑) := by
  exact ((analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mpr h).meromorphicOrderAt_eq

theorem meromorphicAt_pole_iff {F : ℂ → ℂ} {a : ℂ} :
    MeromorphicAt F a ∧ -(d : WithTop ℤ) ≤ meromorphicOrderAt F a ↔
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧ ∀ᶠ z in 𝓝[≠] a, G z = (z - a) ^ d * F z := by
  let P : ℂ → ℂ := fun z ↦ (z - a) ^ d
  have hP : MeromorphicAt P a := by
    dsimp [P]
    fun_prop
  have ho : meromorphicOrderAt P a = (d : WithTop ℤ) := by
    exact meromorphicOrderAt_zpow_id_sub_const
  have horder (m : WithTop ℤ) : -(d : WithTop ℤ) ≤ m ↔ 0 ≤ (d : WithTop ℤ) + m := by
    cases m with
    | top => simp
    | coe n =>
      change ((-d : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) ↔
        ((0 : ℤ) : WithTop ℤ) ≤ ((d + n : ℤ) : WithTop ℤ)
      simp only [WithTop.coe_le_coe]
      omega
  constructor
  · rintro ⟨hF, hbound⟩
    have hPF : MeromorphicAt (P * F) a := hP.mul hF
    have hn : 0 ≤ meromorphicOrderAt (P * F) a := by
      rw [meromorphicOrderAt_mul hP hF, ho]
      exact (horder _).mp hbound
    obtain ⟨G, hG, he⟩ := hPF.meromorphicOrderAt_nonneg_iff.mp hn
    exact ⟨G, hG, he.symm⟩
  · rintro ⟨G, hG, he⟩
    have hneg : MeromorphicAt (fun z : ℂ ↦ (z - a) ^ (-d)) a := by fun_prop
    have hF : MeromorphicAt F a := by
      apply (hneg.mul hG.meromorphicAt).congr
      filter_upwards [he, self_mem_nhdsWithin] with z hz hza
      have hz0 : z - a ≠ 0 := sub_ne_zero.mpr hza
      change (z - a) ^ (-d) * G z = F z
      rw [hz, ← mul_assoc, ← zpow_add₀ hz0]
      simp
    refine ⟨hF, (horder _).mpr ?_⟩
    have hPF : MeromorphicAt (P * F) a := hP.mul hF
    have he' : P * F =ᶠ[𝓝[≠] a] G := he.mono (fun z hz ↦ hz.symm)
    have hn : 0 ≤ meromorphicOrderAt (P * F) a :=
      hPF.meromorphicOrderAt_nonneg_iff.mpr ⟨G, hG, he'⟩
    rw [meromorphicOrderAt_mul hP hF, ho] at hn
    exact hn

theorem curveMeromorphicAt_pole_iff :
    CurveMeromorphicAt f b ∧ -(d : WithTop ℤ) ≤ curveMeromorphicOrderAt f b ↔
      ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧
        ∀ᶠ z in 𝓝[≠] b, g z = curveParameter b z ^ d * f z := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  have ht : e b ∈ e.target := e.map_source hb
  have hsource : ∀ᶠ x in 𝓝 b, x ∈ e.source := e.open_source.mem_nhds hb
  have htarget : ∀ᶠ z in 𝓝 (e b), z ∈ e.target := e.open_target.mem_nhds ht
  have he : Tendsto e (𝓝[≠] b) (𝓝[≠] (e b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(e.continuousAt hb).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hsource.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx hne
    exact fun h ↦ hne (e.injOn hx hb h)
  have hi : Tendsto e.symm (𝓝[≠] (e b)) (𝓝[≠] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Tendsto e.symm (𝓝[≠] (e b)) (𝓝 (e.symm (e b))) :=
      (e.continuousAt_symm ht).tendsto.mono_left nhdsWithin_le_nhds
    rw [e.left_inv hb] at hc
    refine ⟨hc, ?_⟩
    filter_upwards [htarget.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hne
    exact fun h ↦ hne (e.symm.injOn hz ht (by simpa [e.left_inv hb] using h))
  change MeromorphicAt (f ∘ e.symm) (e b) ∧
    -(d : WithTop ℤ) ≤ meromorphicOrderAt (f ∘ e.symm) (e b) ↔ _
  rw [meromorphicAt_pole_iff]
  constructor
  · rintro ⟨G, hG, hGe⟩
    refine ⟨G ∘ e, hG.contDiffAt.contMDiffAt.comp b
      (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb), ?_⟩
    have hh := he.eventually hGe
    filter_upwards [hh, hsource.filter_mono nhdsWithin_le_nhds] with x hx hxs
    simpa [curveParameter, e, e.left_inv hxs] using hx
  · rintro ⟨g, hg, hge⟩
    refine ⟨g ∘ e.symm, (analyticAt_symm_curveChart_iff b hb).mpr hg, ?_⟩
    have hh := hi.eventually hge
    filter_upwards [hh, htarget.filter_mono nhdsWithin_le_nhds] with z hz hzt
    simpa [curveParameter, e, e.right_inv hzt] using hz

end ComplexGeometry
