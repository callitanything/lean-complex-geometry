module

import ComplexGeometry.Manifold.Derivative.LocalInverse
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A differential criterion for local biholomorphisms

Use the same model on source and target. Injectivity is enough in
finite dimension.
-/

public section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {f : X → Y} {x : X}

theorem isLocalDiffeomorphAt_of_injective_mfderiv
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f z)
    (hi : Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f x := by
  let P : E → E := fun z ↦ chartAt E (f x) (f ((chartAt E x).symm z))
  let z₀ := chartAt E x x
  have htarget : z₀ ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hinv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm z₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) htarget
  have heq : (chartAt E x).symm z₀ = x := (chartAt E x).left_inv (mem_chart_source E x)
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ (chartAt E x).target ∧
      f ((chartAt E x).symm z) ∈ (chartAt E (f x)).source ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f ((chartAt E x).symm z) := by
    have h₁ : ∀ᶠ z in 𝓝 z₀, z ∈ (chartAt E x).target :=
      (chartAt E x).open_target.mem_nhds htarget
    have h₂ : ∀ᶠ z in 𝓝 z₀, f ((chartAt E x).symm z) ∈ (chartAt E (f x)).source := by
      have hfx : ContinuousAt f ((chartAt E x).symm z₀) := by
        simpa [heq] using hf.self_of_nhds.continuousAt
      have hc : ContinuousAt (f ∘ (chartAt E x).symm) z₀ :=
        hfx.comp hinv.continuousAt
      apply hc.preimage_mem_nhds
      simpa [heq] using (chartAt E (f x)).open_source.mem_nhds (mem_chart_source E (f x))
    have h₃ : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f ((chartAt E x).symm z) := by
      have hh : {y | ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f y} ∈ 𝓝 ((chartAt E x).symm z₀) := by
        rw [heq]
        exact hf
      exact hinv.continuousAt.preimage_mem_nhds hh
    exact h₁.and (h₂.and h₃)
  have hP : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ ∞ P z := by
    filter_upwards [hnear] with z hz
    have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hz.1
    have h₂ := hz.2.2.comp z h₁
    have h₃ := (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hz.2.1).comp z h₂
    exact h₃.contDiffAt
  have hinj : Injective (fderiv ℂ P z₀) := by
    have hm := hf.self_of_nhds.mdifferentiableAt (by simp)
    rw [hm.mfderiv_abuse] at hi
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hi
    change Injective (fderiv ℂ P z₀) at hi
    exact hi
  have hbij : Bijective (fderiv ℂ P z₀) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hcomp := (isLocalDiffeomorphAt_chartAt (x := x) (mem_chart_source E x)).comp
    𝓘(ℂ, E) E (isLocalDiffeomorphAt_of_bijective_fderiv hP hbij)
  apply isLocalDiffeomorphAt_of_lift (isLocalDiffeomorphAt_chartAt (x := f x) (mem_chart_source E (f x)))
    hcomp hf.self_of_nhds.continuousAt
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  change chartAt E (f x) (f y) = chartAt E (f x) (f ((chartAt E x).symm (chartAt E x y)))
  rw [(chartAt E x).left_inv hy]

theorem isLocalDiffeomorph_of_injective_mfderiv
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (hi : ∀ z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f z)) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f := by
  intro z
  exact isLocalDiffeomorphAt_of_injective_mfderiv (Filter.Eventually.of_forall hf) (hi z)

end ComplexGeometry
