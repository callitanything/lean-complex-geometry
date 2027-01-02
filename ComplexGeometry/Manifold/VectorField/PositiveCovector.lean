module

import ComplexGeometry.Manifold.VectorField.ScalarLift
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.VectorField.ContinuousVelocity

/-!
# Positive lifts of locally exact covectors on a compact manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]

/-- A nowhere vanishing covector given locally by holomorphic differentials
has a continuous tangent field on which its real part is positive. -/
theorem exists_positive_covector_lift (α : X → E →ₗ[ℂ] ℂ) (hα : ∀ x, α x ≠ 0)
    (hl : ∀ x, ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, modelDifferential E ℂ f y = α y) :
    ∃ V : X → E, (∀ x, ContinuousAt (chartVelocity V x) x) ∧
      ∀ x, 0 < (α x (V x)).re := by
  let P (S : Set X) := ∃ V : X → E, (∀ x, ContinuousAt (chartVelocity V x) x) ∧
    (∀ x, 0 ≤ (α x (V x)).re) ∧ ∀ x ∈ S, 0 < (α x (V x)).re
  suffices P univ by
    obtain ⟨V,hV,_,hp⟩ := this
    exact ⟨V,hV,fun x ↦ hp x (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨0,fun _ ↦ continuousAt_chartVelocity_zero (Eventually.of_forall fun _ ↦ rfl),
      fun _ ↦ by simp,fun _ h ↦ h.elim⟩
  · rintro s t hst ⟨V,hV,hn,hp⟩
    exact ⟨V,hV,hn,fun _ hy ↦ hp _ (hst hy)⟩
  · rintro s t ⟨V,hV,hn,hp⟩ ⟨W,hW,hm,hq⟩
    refine ⟨V + W,fun x ↦ continuousAt_chartVelocity_add (hV x) (hW x),?_,?_⟩
    · intro x
      rw [Pi.add_apply,map_add,Complex.add_re]
      exact add_nonneg (hn x) (hm x)
    · intro x hx
      rw [Pi.add_apply,map_add,Complex.add_re]
      rcases hx with hx | hx
      · exact add_pos_of_pos_of_nonneg (hp x hx) (hm x)
      · exact add_pos_of_nonneg_of_pos (hn x) (hq x hx)
  · intro x _
    obtain ⟨f,hf,he⟩ := hl x
    obtain ⟨V,ρ,hρ,hx,hn,hV,hd,_,hz⟩ := exists_nonnegative_scalar_lift hf
      (by rw [he.self_of_nhds]; exact hα x) (U := {y | modelDifferential E ℂ f y = α y}) he
    have h (y : X) : (α y (V y)).re = ρ y := by
      rw [← Complex.ofReal_re (ρ y), ← hd y]
      by_cases hy : modelDifferential E ℂ f y = α y
      · rw [hy]
      · rw [(hz y hy).self_of_nhds,map_zero,map_zero]
    refine ⟨{y | 0 < ρ y},mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hρ).mem_nhds (show (0 : ℝ) < ρ x by rw [hx]; norm_num)),
      V,hV,fun y ↦ by rw [h]; exact hn y,fun y hy ↦ by rw [h]; exact hy⟩

end ComplexGeometry
