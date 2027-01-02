module

import ComplexGeometry.Analysis.Coordinate.RegularCoordinates
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Straightening an equation detected by a transverse arc

Order one along a single holomorphic arc forces a nonzero differential.
Choose the actual equation as the first coordinate in a product chart.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {x : M} {g : M → ℂ} {c : ℂ → M}

theorem exists_chart_of_transverse_arc (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) (hx : c 0 = x)
    (h : analyticOrderAt (g ∘ c) 0 = 1) :
    ∃ (P : Submodule ℂ E) (e : OpenPartialHomeomorph M (ℂ × P)),
      x ∈ e.source ∧ (e x).1 = 0 ∧
      (∀ᶠ y in 𝓝 x, (e y).1 = g y) ∧
      (∀ᶠ q in 𝓝 (e x), ContMDiffAt 𝓘(ℂ, ℂ × P) 𝓘(ℂ, E) ∞ e.symm q) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let C := chartAt E x
  have hxC : x ∈ C.source := mem_chart_source E x
  let G : E → ℂ := g ∘ C.symm
  let B : ℂ → E := C ∘ c
  have hG : AnalyticAt ℂ G (C x) := (analyticAt_symm_chart_iff x hxC).mpr hg
  have hC : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ C x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hxC
  have hB : ContDiffAt ℂ 1 B 0 := by
    have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ B 0 := (hx ▸ hC).comp 0 hc
    exact hh.contDiffAt.of_le (by simp)
  obtain ⟨T, hT, hBT⟩ := hB.contDiffOn le_rfl (by simp)
  have hBa : AnalyticAt ℂ B 0 := (hBT.differentiableOn (by simp)).analyticAt hT
  have hB0 : B 0 = C x := by simp [B, hx]
  have hGB : AnalyticAt ℂ (G ∘ B) 0 := hG.comp_of_eq hBa hB0
  have he : (g ∘ c) =ᶠ[𝓝 (0 : ℂ)] (G ∘ B) := by
    filter_upwards [hc.continuousAt.eventually (hx ▸ C.open_source.mem_nhds hxC)] with z hz
    simp only [comp_apply, G, B, C.left_inv hz]
  have hgc : AnalyticAt ℂ (g ∘ c) 0 := hGB.congr he.symm
  have hg0 : g x = 0 := by
    have hh : (g ∘ c) 0 = 0 := hgc.analyticOrderAt_ne_zero.mp (by rw [h]; exact one_ne_zero)
    simpa [hx] using hh
  have hder : deriv (g ∘ c) 0 ≠ 0 := by
    have hh := analyticOrderAt_deriv_of_pos hgc (n := 0) (by simpa using h)
    have ha : AnalyticAt ℂ (deriv (g ∘ c)) 0 := by
      have hh := ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt
        (fderiv ℂ (g ∘ c) 0)).comp hgc.fderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) ∘ fderiv ℂ (g ∘ c)) =
          deriv (g ∘ c) := by
        funext z
        exact fderiv_apply_one_eq_deriv
      rw [heq] at hh
      exact hh
    exact (analyticOrderAt_eq_zero.mp hh).resolve_left (not_not.mpr ha)
  have hne : fderiv ℂ G (C x) ≠ 0 := by
    intro hz
    apply hder
    have hh := fderiv_comp (0 : ℂ) (by simpa [hB0] using hG.differentiableAt) hBa.differentiableAt
    rw [hB0, hz, ContinuousLinearMap.zero_comp] at hh
    have hgcder : fderiv ℂ (g ∘ c) 0 = 0 := by
      exact (Filter.EventuallyEq.fderiv_eq he).trans hh
    rw [← fderiv_apply_one_eq_deriv, hgcder]
    rfl
  obtain ⟨P, D, hDC, hDa, hDi, hfirst⟩ := exists_regular_coordinates hG hne
  let e := C.trans D
  have hex : x ∈ e.source := ⟨hxC, hDC⟩
  have hfirstx : (e x).1 = 0 := by
    rw [show (e x).1 = G (C x) from hfirst (C x) hDC, show G (C x) = g x by simp [G, C.left_inv hxC], hg0]
  refine ⟨P, e, hex, hfirstx, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hex] with y hy
    change (D (C y)).1 = g y
    rw [hfirst (C y) hy.2]
    exact congrArg g (C.left_inv hy.1)
  · have he_target : e x ∈ D.target := D.map_source hDC
    have hback : D.symm (e x) = C x := D.left_inv hDC
    have ha : AnalyticAt ℂ (fun q ↦ D.symm q) (e x) := hDi
    filter_upwards [ha.eventually_analyticAt, D.open_target.mem_nhds he_target,
      (D.continuousAt_symm he_target).eventually (by
        rw [hback]
        exact C.open_target.mem_nhds (C.map_source hxC))] with q hq hqD hqC
    have hChart : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ C.symm (D.symm q) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hqC
    exact hChart.comp q hq.contDiffAt.contMDiffAt

end ComplexGeometry
