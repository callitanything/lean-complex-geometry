module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Manifold.Derivative.LocalInverse
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts

/-!
# A local holomorphic left inverse for an immersion
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

theorem exists_local_leftInverse_of_injective_mfderiv
    (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) {b : B}
    (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    ∃ r : M → B, r (i b) = b ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ r (i b) ∧
      r ∘ i =ᶠ[𝓝 b] id := by
  let c := chartAt E (i b)
  have hc := isLocalDiffeomorphAt_chartAt (mem_chart_source E (i b))
  let u := modelDifferential F E (c ∘ i) b
  have hu : Injective u := by
    change Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (c ∘ i) b)
    rw [mfderiv_comp b (hc.contMDiffAt.mdifferentiableAt (by simp))
      ((hi b).mdifferentiableAt (by simp))]
    exact (hc.mfderivToContinuousLinearEquiv (by simp)).injective.comp hd
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let p := v.toContinuousLinearMap
  let g : M → F := p ∘ c
  have hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p := p.contDiff.contMDiff
  have hg : IsLocalDiffeomorphAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (g ∘ i) b := by
    apply isLocalDiffeomorphAt_of_injective_mfderiv
    · filter_upwards [hi.continuous.continuousAt.eventually
        (c.open_source.mem_nhds (mem_chart_source E (i b)))] with x hx
      have h := (isLocalDiffeomorphAt_chartAt hx).contMDiffAt
      exact ((hp _).comp _ h).comp _ (hi x)
    · change Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,F) (p ∘ (c ∘ i)) b)
      rw [mfderiv_comp b ((hp _).mdifferentiableAt (by simp))
        ((hc.contMDiffAt.comp b (hi b)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, p.fderiv]
      have he : v ∘ₗ u = LinearMap.id := hv
      exact (show Injective (v ∘ₗ u) from he.symm ▸ injective_id)
  have hi' : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ hg.localInverse (g (i b)) :=
    hg.localInverse_isLocalDiffeomorphAt.contMDiffAt
  have h' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g (i b) := (hp _).comp _ hc.contMDiffAt
  refine ⟨hg.localInverse ∘ g, hg.localInverse_left_inv hg.localInverse_mem_target,
    hi'.comp (i b) h', ?_⟩
  exact hg.localInverse_eventuallyEq_left

end ComplexGeometry
