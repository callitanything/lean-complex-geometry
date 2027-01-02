module

import ComplexGeometry.Fibration.Stein.RankOne.VerticalConstant
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Submersion.SubmersionChart
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A scalar factor through a submersion in rank one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f g : X → ℂ}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
  (hfg : ∀ (y : X) (v w : E),
    modelDifferential E ℂ f y v * modelDifferential E ℂ g y w =
    modelDifferential E ℂ f y w * modelDifferential E ℂ g y v)

include e hf hg hfg in
theorem exists_scalar_factor_of_cross {x : X}
    (hx : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a (g x) ∧ f =ᶠ[𝓝 x] a ∘ g := by
  obtain ⟨u,h⟩ := exists_local_coordinates e hg hx
  let q := fun y ↦ (u (chartAt E x y), g y)
  change IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x at h
  let r := h.localInverse
  let F := f ∘ r
  have he (z : ℂ × ℂ) (hz : z ∈ r.source) :
      g ∘ r =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [r.open_source.mem_nhds hz] with y hy
    exact congrArg Prod.snd (h.localInverse_right_inv hy)
  have ht : ∀ᶠ z in 𝓝 (q x), DifferentiableAt ℂ F z ∧
      ∀ v : ℂ, fderiv ℂ F z (v,0) = 0 := by
    filter_upwards [r.open_source.mem_nhds h.localInverse_mem_source] with z hz
    have hd := (r.isLocalDiffeomorphAt _ _ _ hz).contMDiffAt
    refine ⟨((hf (r z)).comp z hd).contDiffAt.differentiableAt (by simp),?_⟩
    intro v
    let D := modelDifferential (ℂ × ℂ) E r z
    have hD (w : ℂ × ℂ) : modelDifferential E ℂ g (r z) (D w) = w.2 := by
      have ha := (he z hz).mfderiv_eq (I := 𝓘(ℂ,ℂ × ℂ)) (I' := 𝓘(ℂ))
      rw [mfderiv_comp z ((hg _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv,hasFDerivAt_snd.fderiv] at ha
      exact DFunLike.congr_fun ha w
    have hc := hfg (r z) (D (v,0)) (D (0,1))
    rw [hD,hD,mul_one,mul_zero] at hc
    have hh := mfderiv_comp z ((hf (r z)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hh
    exact (DFunLike.congr_fun hh (v,0)).trans hc
  let a := fun w ↦ F ((q x).1,w)
  refine ⟨a,?_,?_⟩
  · have hc : ContDiffAt ℂ ∞ F (q x) := ((hf _).comp _ h.contMDiffAt_localInverse).contDiffAt
    have hd : ContDiffAt ℂ 1 a (g x) :=
      (hc.comp (g x) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    obtain ⟨V,hV,hfV⟩ := hd.contDiffOn le_rfl (by simp)
    exact (hfV.differentiableOn (by simp)).analyticAt hV
  · filter_upwards [h.localInverse_eventuallyEq_left,
      h.contMDiffAt.continuousAt.eventually (eventually_eq_snd_of_vertical_deriv ht)] with y hy hy'
    exact (congrArg f hy.symm).trans hy'

end ComplexGeometry
