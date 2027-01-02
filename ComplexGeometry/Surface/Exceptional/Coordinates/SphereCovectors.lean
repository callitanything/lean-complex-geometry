module

import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Holomorphic covectors in surface charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem pick_covector (e : E ≃L[ℂ] ℂ × ℂ) {v : E} (hv : v ≠ 0) :
    ∃ L : E →L[ℂ] ℂ, L v ≠ 0 := by
  by_cases h : (e v).1 = 0
  · refine ⟨(ContinuousLinearMap.snd ℂ ℂ ℂ).comp e.toContinuousLinearMap,fun he ↦ ?_⟩
    exact hv (e.injective (by rw [map_zero]; exact Prod.ext h he))
  · exact ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).comp e.toContinuousLinearMap,h⟩

theorem regular_covector [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ)
    {a : RiemannSphere} {f : RiemannSphere → E →ₗ[ℂ] ℂ}
    (hf : ∀ v, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x ↦ f x v) a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (fun x ↦ (f x).toContinuousLinearMap) a := by
  let L := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp e.toContinuousLinearMap
  let R := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp e.toContinuousLinearMap
  let u := e.symm (1,0)
  let v := e.symm (0,1)
  have hc (y : E) : L y • u + R y • v = y := by
    apply e.injective
    simp [u,v,L,R]
  have hl : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (fun x ↦ f x u • L + f x v • R) a :=
    ((hf u).smul contMDiffAt_const).add ((hf v).smul contMDiffAt_const)
  apply hl.congr_of_eventuallyEq
  refine Eventually.of_forall fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_
  change f x y = f x u * L y + f x v * R y
  calc
    _ = f x (L y • u + R y • v) := congrArg (f x) (hc _).symm
    _ = _ := by simp [mul_comm]

theorem regular_near [CompleteSpace F] {a : RiemannSphere} {f : RiemannSphere → F}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,F) ∞ f a) :
    ∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,F) ∞ f x := by
  let e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source _ _
  have ht : AnalyticAt ℂ (f ∘ e.symm) (e a) := (analyticAt_symm_chart_iff a ha).mpr hf
  filter_upwards [(e.continuousAt ha).tendsto.eventually ht.eventually_analyticAt,
    e.open_source.mem_nhds ha] with x hx hx'
  exact (analyticAt_symm_chart_iff a hx').mp hx

theorem affine_analytic [CompleteSpace F] {z : ℂ} {f : RiemannSphere → F}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,F) ∞ f ↑z) :
    AnalyticAt ℂ (fun w : ℂ ↦ f ↑w) z := by
  simpa [comp_def] using (analyticAt_symm_chart_iff (↑z : RiemannSphere)
    (mem_chart_source ℂ (↑z : RiemannSphere))).mpr hf

end ExceptionalNeighborhood

end ComplexGeometry
