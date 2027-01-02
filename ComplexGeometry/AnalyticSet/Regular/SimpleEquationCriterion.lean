module

public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Manifold.Chart.ChartFunctions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regular points and simple equations in a chart
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}

/-- Simple zeros of an equation in any chart are detected by holomorphic arcs. -/
theorem exists_transverse_arc_iff_chart (hc : x ∈ (chartAt E c).source)
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x) (hz : f x = 0) :
    (∃ d : ℂ → M, d 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 ∧
      analyticOrderAt (f ∘ d) 0 = 1) ↔
    fderiv ℂ (f ∘ (chartAt E c).symm) (chartAt E c x) ≠ 0 := by
  let C := chartAt E c
  let F : E → ℂ := f ∘ C.symm
  have hF : AnalyticAt ℂ F (C x) := (analyticAt_symm_chart_iff c hc).mpr hf
  have hC : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ C x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hc
  constructor
  · rintro ⟨d, hd0, hd, ho⟩
    let B : ℂ → E := C ∘ d
    have hB : ContDiffAt ℂ 1 B 0 := ((hd0 ▸ hC).comp 0 hd).contDiffAt.of_le (by simp)
    obtain ⟨T, hT, hBT⟩ := hB.contDiffOn le_rfl (by simp)
    have hBa : AnalyticAt ℂ B 0 := (hBT.differentiableOn (by simp)).analyticAt hT
    have hB0 : B 0 = C x := by simp [B, hd0]
    have hFB : AnalyticAt ℂ (F ∘ B) 0 := hF.comp_of_eq hBa hB0
    have he : (f ∘ d) =ᶠ[𝓝 (0 : ℂ)] (F ∘ B) := by
      filter_upwards [hd.continuousAt.eventually (hd0 ▸ C.open_source.mem_nhds hc)] with z hz
      simp only [comp_apply, F, B, C.left_inv hz]
    have hfd : AnalyticAt ℂ (f ∘ d) 0 := hFB.congr he.symm
    have hder : deriv (f ∘ d) 0 ≠ 0 := by
      have hh := analyticOrderAt_deriv_of_pos hfd (n := 0) (by simpa using ho)
      have ha : AnalyticAt ℂ (deriv (f ∘ d)) 0 := by
        have hh := ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt
          (fderiv ℂ (f ∘ d) 0)).comp hfd.fderiv
        have heq : ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) ∘ fderiv ℂ (f ∘ d)) =
            deriv (f ∘ d) := by
          funext z
          exact fderiv_apply_one_eq_deriv
        rw [heq] at hh
        exact hh
      exact (analyticOrderAt_eq_zero.mp hh).resolve_left (not_not.mpr ha)
    intro hn
    apply hder
    have hh := fderiv_comp (0 : ℂ) (by simpa [hB0] using hF.differentiableAt) hBa.differentiableAt
    rw [hB0, hn, ContinuousLinearMap.zero_comp] at hh
    have hfdder : fderiv ℂ (f ∘ d) 0 = 0 := (Filter.EventuallyEq.fderiv_eq he).trans hh
    rw [← fderiv_apply_one_eq_deriv, hfdder]
    rfl
  · intro hn
    have hv : ∃ v : E, fderiv ℂ F (C x) v ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hn
      ext v
      simpa using hh v
    obtain ⟨v, hv⟩ := hv
    let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
    let k : ℂ → E := fun z ↦ C x + L z
    let d : ℂ → M := C.symm ∘ k
    have hk0 : k 0 = C x := by simp [k, L]
    have htarget : C x ∈ C.target := C.map_source hc
    have hkd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ k 0 :=
      (contDiffAt_const.add L.contDiff.contDiffAt).contMDiffAt
    have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 := by
      exact (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas c) htarget).comp_of_eq hkd hk0
    have hd0 : d 0 = x := by simp [d, hk0, C.left_inv hc]
    have hline : AnalyticAt ℂ (F ∘ k) 0 := hF.comp_of_eq
      (analyticAt_const.add (L.analyticAt 0)) hk0
    have hline0 : (F ∘ k) 0 = 0 := by simp [F, hk0, C.left_inv hc, hz]
    have hder : deriv (F ∘ k) 0 ≠ 0 := by
      have hh : HasFDerivAt F (fderiv ℂ F (C x)) (C x + L 0) := by
        simpa [L] using hF.differentiableAt.hasFDerivAt
      have hcomp := hh.comp_hasDerivAt 0 (L.hasDerivAt.const_add (C x))
      rw [hcomp.deriv]
      simpa [L] using hv
    have horder : analyticOrderAt (F ∘ k) 0 = 1 :=
      hline.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hline0 hder
    have he : (f ∘ d) =ᶠ[𝓝 (0 : ℂ)] (F ∘ k) :=
      Filter.Eventually.of_forall (fun _ ↦ rfl)
    exact ⟨d, hd0, hd, (analyticOrderAt_congr he).trans horder⟩

theorem mem_hypersurfaceRegularLocus_of_chart (hc : x ∈ (chartAt E c).source)
    {F : E → ℂ} (hF : AnalyticAt ℂ F (chartAt E c x))
    (hz : F (chartAt E c x) = 0) (hn : fderiv ℂ F (chartAt E c x) ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ F (chartAt E c y) = 0) :
    x ∈ hypersurfaceRegularLocus E Z := by
  let e := chartAt E c
  let f : M → ℂ := F ∘ e
  have hfx : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x := by
    apply (analyticAt_symm_chart_iff c hc).mp
    apply hF.congr
    filter_upwards [e.open_target.mem_nhds (e.map_source hc)] with y hy
    change F y = F (e (e.symm y))
    rw [e.right_inv hy]
  have hf0 : f x = 0 := hz
  have hder : fderiv ℂ (f ∘ e.symm) (e x) ≠ 0 := by
    have he : (f ∘ e.symm) =ᶠ[𝓝 (e x)] F := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hc)] with y hy
      change F (e (e.symm y)) = F y
      rw [e.right_inv hy]
    rw [he.fderiv_eq]
    exact hn
  obtain ⟨d, hd0, hd, ho⟩ := (exists_transverse_arc_iff_chart hc hfx hf0).mpr hder
  exact ⟨hs.self_of_nhds.mpr hz, f, hfx, hs, d, hd0, hd, ho⟩

end ComplexGeometry
