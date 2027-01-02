module

public import ComplexGeometry.Curve.Germ.CurveOrder
import Mathlib.Analysis.Analytic.Order
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Detecting a simple zero by the manifold derivative
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

private theorem analyticOrderAt_one_iff {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hx : f x = 0) :
    analyticOrderAt f x = 1 ↔ Surjective (fderiv ℂ f x) := by
  rw [ContinuousLinearMap.surjective_iff_ne_zero,← norm_ne_zero_iff,
    ← norm_deriv_eq_norm_fderiv,norm_ne_zero_iff]
  refine ⟨fun h ↦ ?_,hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hx⟩
  have he := hf.analyticOrderAt_deriv_add_one
  simp only [hx,sub_zero,h] at he
  apply hf.deriv.analyticOrderAt_eq_zero.mp
  have hc : AddLECancellable (1 : ℕ∞) := ENat.addLECancellable_of_ne_top (by simp)
  apply le_antisymm _ zero_le
  apply hc
  rw [add_zero,add_comm,he]

theorem curveOrderAt_eq_one_iff_surjective {B : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    {f : B → ℂ} {b : B} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) (hz : f b = 0) :
    curveOrderAt f b = 1 ↔ Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) f b) := by
  have ha := (analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mpr hf
  have he : (f ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) = 0 := by
    rw [comp_apply,(chartAt ℂ b).left_inv (mem_chart_source ℂ b),hz]
  rw [curveOrderAt,analyticOrderAt_one_iff ha he,
    (hf.mdifferentiableAt (by simp)).mfderiv_abuse]
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

end ComplexGeometry
