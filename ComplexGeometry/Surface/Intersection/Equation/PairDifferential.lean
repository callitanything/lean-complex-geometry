module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A pair of scalar equations as local coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem modelDifferential_linear_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : F →L[ℂ] ℂ) {p : M → F} (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) (v : E) :
    modelDifferential E ℂ (a ∘ p) x v = a (modelDifferential E F p x v) := by
  unfold modelDifferential
  rw [mfderiv_comp x (a.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    (h.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,a.fderiv]
  rfl

theorem isLocalDiffeomorphAt_of_injective_pair (e : E ≃L[ℂ] ℂ × ℂ)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hi : Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ g x))) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (f y,g y)) x := by
  let p (y : M) := e.symm (f y,g y)
  have hd : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y := by
    filter_upwards [eventually_contMDiffAt_scalar hf,eventually_contMDiffAt_scalar hg] with y hy hy'
    exact e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp y (hy.prodMk_space hy')
  let a := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp e.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp e.toContinuousLinearMap
  have ha : a ∘ p = f := by
    funext y
    change (e (e.symm _)).1 = _
    rw [e.apply_symm_apply]
  have hb : b ∘ p = g := by
    funext y
    change (e (e.symm _)).2 = _
    rw [e.apply_symm_apply]
  have hp : Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) p x) := by
    change Injective (modelDifferential E E p x)
    intro v w he
    change modelDifferential E E p x v = modelDifferential E E p x w at he
    apply hi
    change (modelDifferential E ℂ f x v,modelDifferential E ℂ g x v) =
      (modelDifferential E ℂ f x w,modelDifferential E ℂ g x w)
    rw [← ha,← hb,modelDifferential_linear_comp a hd.self_of_nhds,
      modelDifferential_linear_comp b hd.self_of_nhds,he,
      modelDifferential_linear_comp a hd.self_of_nhds,modelDifferential_linear_comp b hd.self_of_nhds]
  have he : e ∘ p = fun y ↦ (f y,g y) := funext fun y ↦ e.apply_symm_apply _
  rw [← he]
  exact (isLocalDiffeomorphAt_of_injective_mfderiv hd hp).comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ)
    (e.toDiffeomorph.isLocalDiffeomorph (p x))

end ComplexGeometry
