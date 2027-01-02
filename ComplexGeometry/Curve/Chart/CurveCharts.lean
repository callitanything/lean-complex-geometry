module

public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Holomorphic maps to curves in local coordinates

The charts need not be centered at the point of evaluation. A nonsurjective
differential to a curve vanishes, and the derivative of the expression
in these charts is then zero.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (a : M) (b : B) {z : E}

include hp

theorem analyticAt_curveChart (hz : z ∈ (chartAt E a).target)
    (hb : p ((chartAt E a).symm z) ∈ (chartAt ℂ b).source) :
    AnalyticAt ℂ (chartAt ℂ b ∘ p ∘ (chartAt E a).symm) z := by
  let S : Set E := (chartAt E a).target ∩
    (p ∘ (chartAt E a).symm) ⁻¹' (chartAt ℂ b).source
  have hS : IsOpen S := (hp.continuous.continuousOn.comp
    (chartAt E a).continuousOn_invFun (fun _ _ ↦ mem_univ _)).isOpen_inter_preimage
      (chartAt E a).open_target (chartAt ℂ b).open_source
  have hD : DifferentiableOn ℂ (chartAt ℂ b ∘ p ∘ (chartAt E a).symm) S := by
    intro y hy
    have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a).symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hy.1
    have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (chartAt ℂ b) (p ((chartAt E a).symm y)) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hy.2
    exact ((((ht.comp _ hp.contMDiffAt).comp _ hs).mdifferentiableAt (by simp)).differentiableAt).differentiableWithinAt
  exact hD.analyticOnNhd_of_finiteDimensional hS z ⟨hz, hb⟩

omit [FiniteDimensional ℂ E] in
theorem fderiv_curveChart_eq_zero (hz : z ∈ (chartAt E a).target)
    (hb : p ((chartAt E a).symm z) ∈ (chartAt ℂ b).source)
    (hc : ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p ((chartAt E a).symm z))) :
    fderiv ℂ (chartAt ℂ b ∘ p ∘ (chartAt E a).symm) z = 0 := by
  have hzero : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p ((chartAt E a).symm z) = 0 := by
    by_contra hn
    apply hc
    let L : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p ((chartAt E a).symm z)
    change Surjective L
    have hL : L ≠ 0 := hn
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra h
      apply hL
      ext v
      simpa using not_exists.mp h v
    intro c
    refine ⟨(c / L v) • v, ?_⟩
    simp [hv]
  have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (chartAt ℂ b) (p ((chartAt E a).symm z)) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb
  have he := mfderiv_comp z ((ht.comp _ hp.contMDiffAt).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [mfderiv_comp _ (ht.mdifferentiableAt (by simp)) (hp.contMDiffAt.mdifferentiableAt (by simp)), hzero] at he
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at he
  rw [mfderiv_eq_fderiv] at he
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun l ↦ (NormedSpace.fromTangentSpace (𝕜 := ℂ) ((chartAt ℂ b ∘ p ∘
    (chartAt E a).symm) z)) (l ((NormedSpace.fromTangentSpace (𝕜 := ℂ) z).symm v))) he
  simpa [Function.comp_assoc] using hv

end ComplexGeometry
