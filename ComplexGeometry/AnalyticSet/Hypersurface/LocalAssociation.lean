module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Local equations up to a holomorphic unit

The multiplier is a germ at a point. No regularity of the two functions
is necessary for this relation. If the first function has a dense nonzero
locus nearby, the value of the multiplier at the point is unique.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {f g k : M → ℂ} {x : M}

/-- The second equation is a multiple of the first by a holomorphic unit. -/
def LocallyAssociatedAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (f g : M → ℂ) (x : M) : Prop :=
  ∃ u : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ u x ∧ u x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, g y = u y * f y

namespace LocallyAssociatedAt

theorem of_eventuallyEq (h : f =ᶠ[𝓝 x] g) : LocallyAssociatedAt E f g x := by
  refine ⟨fun _ ↦ 1, contMDiffAt_const, one_ne_zero, ?_⟩
  filter_upwards [h] with y hy
  simpa using hy.symm

theorem refl (f : M → ℂ) (x : M) : LocallyAssociatedAt E f f x := by
  exact of_eventuallyEq (Filter.EventuallyEq.rfl)

theorem symm (h : LocallyAssociatedAt E f g x) : LocallyAssociatedAt E g f x := by
  obtain ⟨u, hu, hne, he⟩ := h
  refine ⟨fun y ↦ (u y)⁻¹, hu.inv₀ hne, inv_ne_zero hne, ?_⟩
  filter_upwards [he, hu.continuousAt.eventually_ne hne] with y hy hyn
  rw [hy, ← mul_assoc, inv_mul_cancel₀ hyn, one_mul]

theorem trans (h : LocallyAssociatedAt E f g x) (h' : LocallyAssociatedAt E g k x) :
    LocallyAssociatedAt E f k x := by
  obtain ⟨u, hu, hune, he⟩ := h
  obtain ⟨v, hv, hvne, he'⟩ := h'
  refine ⟨fun y ↦ v y * u y, hv.mul hu, mul_ne_zero hvne hune, ?_⟩
  filter_upwards [he, he'] with y hy hy'
  rw [hy', hy, mul_assoc]

theorem comp (h : LocallyAssociatedAt E f g x) {φ : N → M} {y : N}
    (hφ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ φ y) (hy : φ y = x) :
    LocallyAssociatedAt F (f ∘ φ) (g ∘ φ) y := by
  obtain ⟨u, hu, hne, he⟩ := h
  refine ⟨u ∘ φ, ?_, ?_, ?_⟩
  · have hu' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ u (φ y) := by simpa [hy] using hu
    exact hu'.comp y hφ
  · simpa [Function.comp_def, hy] using hne
  · have ht : Tendsto φ (𝓝 y) (𝓝 x) := by
      rw [← hy]
      exact hφ.continuousAt
    exact ht.eventually he

theorem ne_zero_iff (h : LocallyAssociatedAt E f g x) : f x ≠ 0 ↔ g x ≠ 0 := by
  obtain ⟨u, hu, hne, he⟩ := h
  have heq := he.self_of_nhds
  rw [heq]
  exact (mul_ne_zero_iff_left hne).symm

theorem unique_value (hd : ∃ᶠ y in 𝓝 x, f y ≠ 0) {u v : M → ℂ}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (he : ∀ᶠ y in 𝓝 x, g y = u y * f y) (he' : ∀ᶠ y in 𝓝 x, g y = v y * f y) :
    u x = v x := by
  by_contra hne
  have hdiff : ∀ᶠ y in 𝓝 x, u y - v y ≠ 0 :=
    (hu.sub hv).eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨y, hfy, hdy, hy, hy'⟩ := (hd.and_eventually (hdiff.and (he.and he'))).exists
  have heq : u y = v y := mul_right_cancel₀ hfy (hy.symm.trans hy')
  exact hdy (sub_eq_zero.mpr heq)

end LocallyAssociatedAt
end ComplexGeometry
