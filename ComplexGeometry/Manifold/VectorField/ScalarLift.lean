module

import ComplexGeometry.Manifold.VectorField.LiftSupport
import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.VectorField.ContinuousVelocity

/-!
# A localized tangent field with nonnegative scalar derivative
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {x : X} {f : X → ℂ} {U : Set X}

theorem exists_nonnegative_scalar_lift (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : modelDifferential E ℂ f x ≠ 0) (hU : U ∈ 𝓝 x) :
    ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ ρ x = 1 ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0) := by
  obtain ⟨v,ρ,hρ,hx,h₀,h₁⟩ := exists_nonnegative_lift_weight hf hd hU
  let g y := chartDifferential E ℂ f x y v
  let u (y : X) := ((ρ y : ℂ) / g y) • v
  let V (y : X) := tangentCoordChange 𝓘(ℂ,E) x y y (u y)
  have hz (y : X) (h : ρ y = 0) : V y = 0 := by
    simp only [V,u,h,Complex.ofReal_zero,zero_div,zero_smul,map_zero]
  have ht (y : X) (h : y ∉ tsupport ρ) : ∀ᶠ z in 𝓝 y, V z = 0 := by
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds h] with z h'
    exact hz z (image_eq_zero_of_notMem_tsupport h')
  refine ⟨V,ρ,hρ,hx,h₀,?_,?_,hz,fun y hy ↦ ht y (fun h ↦ hy (h₁ y h).1)⟩
  · intro y
    by_cases hy : y ∈ tsupport ρ
    · obtain ⟨_,hys,hn,hg⟩ := h₁ y hy
      have hu : ContinuousAt u y :=
        ((Complex.continuous_ofReal.continuousAt.comp hρ.continuousAt).div hg hn).smul continuousAt_const
      apply continuousAt_chartVelocity_of_fixed hys
      apply hu.congr_of_eventuallyEq
      filter_upwards [(chartAt E x).open_source.mem_nhds hys] with z hs
      exact (preferredToChart hs).apply_symm_apply (u z)
    · exact continuousAt_chartVelocity_zero (ht y hy)
  · intro y
    by_cases hy : y ∈ tsupport ρ
    · obtain ⟨_,hys,hn,_⟩ := h₁ y hy
      change modelDifferential E ℂ f y ((preferredToChart hys).symm (u y)) = _
      rw [← chartDifferential_scalar hys]
      unfold u
      rw [map_smul,smul_eq_mul]
      exact div_mul_cancel₀ _ hn
    · have h := image_eq_zero_of_notMem_tsupport hy
      rw [hz y h,h,map_zero,Complex.ofReal_zero]

end ComplexGeometry
