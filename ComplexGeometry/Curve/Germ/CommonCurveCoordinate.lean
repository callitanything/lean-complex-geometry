module

import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# A common coordinate for two immersed curve germs

A linear functional avoiding the two tangent directions provides
a simultaneous local parameter. The tangent lines may coincide.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_common_covector {u v : ℂ →ₗ[ℂ] E} (hu : Injective u) (hv : Injective v) :
    ∃ p : E →L[ℂ] ℂ, p (u 1) ≠ 0 ∧ p (v 1) ≠ 0 := by
  obtain ⟨r,hr⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  obtain ⟨s,hs⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hv)
  have h₁ : r (u 1) = 1 := DFunLike.congr_fun hr 1
  have h₂ : s (v 1) = 1 := DFunLike.congr_fun hs 1
  by_cases hrv : r (v 1) = 0
  · by_cases hsu : s (u 1) = 0
    · refine ⟨(r+s).toContinuousLinearMap,?_,?_⟩ <;> simp [h₁,h₂,hrv,hsu]
    exact ⟨s.toContinuousLinearMap,hsu,h₂.symm ▸ one_ne_zero⟩
  exact ⟨r.toContinuousLinearMap,h₁.symm ▸ one_ne_zero,hrv⟩

variable {B C M : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

omit [FiniteDimensional ℂ E] in
theorem isLocalDiffeomorphAt_of_covector {f : B → E} {b : B}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f b) (p : E →L[ℂ] ℂ)
    (hn : p (modelDifferential ℂ E f b 1) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ f) b := by
  have hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p := p.contDiff.contMDiff
  apply isLocalDiffeomorphAt_of_injective_mfderiv
    (eventually_contMDiffAt_scalar ((hp _).comp b hf))
  rw [mfderiv_comp b ((hp _).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,p.fderiv]
  let q := p.toLinearMap.comp (modelDifferential ℂ E f b)
  have hq (z : ℂ) : q z = z * q 1 := by
    simpa using q.map_smul z (1 : ℂ)
  change Injective q
  intro z w h
  exact mul_right_cancel₀ (show q 1 ≠ 0 from hn) ((hq z).symm.trans (h.trans (hq w)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ) ∞ B] in
private theorem injective_chart_comp {i : B → M} {b : B}
    (hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ i b)
    (hdi : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b)) {x : M} (hx : i b ∈ (chartAt E x).source) :
    Injective (modelDifferential ℂ E (chartAt E x ∘ i) b) := by
  have ht := isLocalDiffeomorphAt_chartAt hx
  change Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (chartAt E x ∘ i) b)
  rw [mfderiv_comp b (ht.contMDiffAt.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))]
  exact (ht.mfderivToContinuousLinearEquiv (by simp)).injective.comp hdi

theorem exists_common_curve_coordinate {i : B → M} {j : C → M} {b : B} {c : C}
    (hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ i b)
    (hj : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ j c)
    (hdi : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
    (hdj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j c)) (he : i b = j c) :
    ∃ p : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ p (i b) ∧
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ i) b ∧
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ j) c := by
  have h₁ := mem_chart_source E (i b)
  have h₂ : j c ∈ (chartAt E (i b)).source := he ▸ h₁
  obtain ⟨q,hq,hq'⟩ := exists_common_covector
    (injective_chart_comp hi hdi h₁) (injective_chart_comp hj hdj h₂)
  have hf := (isLocalDiffeomorphAt_chartAt h₁).contMDiffAt
  have hg := (isLocalDiffeomorphAt_chartAt h₂).contMDiffAt
  exact ⟨q ∘ chartAt E (i b),q.contDiff.contMDiff.contMDiffAt.comp _ hf,
    isLocalDiffeomorphAt_of_covector (hf.comp b hi) q hq,
    isLocalDiffeomorphAt_of_covector (hg.comp c hj) q hq'⟩

end ComplexGeometry
