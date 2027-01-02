module

import ComplexGeometry.Manifold.Germ.RegularGerm
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
import ComplexGeometry.Manifold.Submersion.Kernel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Regular equations of a smooth hypersurface

A defining equation is allowed away from the hypersurface, where it
must be a unit. Two regular equations of the same germ differ by a unit.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- A local equation with a simple zero at each incident point. -/
structure IsRegularEquationAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (S : Set M)
    (f : M → ℂ) (x : M) : Prop where
  regular : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x
  eq_zero : ∀ᶠ y in 𝓝 x, f y = 0 ↔ y ∈ S
  surjective : f x = 0 → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)

namespace IsRegularEquationAt

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {f g : M → ℂ} {x : M} {S : Set M} (hf : IsRegularEquationAt E S f x)

include hf

theorem zero_iff : f x = 0 ↔ x ∈ S := hf.eq_zero.self_of_nhds

theorem frequently_ne_zero : ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
  by_contra h
  have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    exact (not_frequently.mp h).mono fun _ hy ↦ not_ne_iff.mp hy
  have hd := hf.surjective he.eq_of_nhds
  have h0 := ((hasMFDerivAt_const (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) (0 : ℂ) x
    ).congr_of_eventuallyEq_abuse he).mfderiv
  rw [h0] at hd
  obtain ⟨v,hv⟩ := hd (1 : ℂ)
  exact one_ne_zero (show (0 : ℂ) = 1 from hv).symm

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]

theorem divides (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ S → g y = 0) :
    ∃ u : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x ∧ ∀ᶠ y in 𝓝 x, g y = u y * f y := by
  by_cases hx : f x = 0
  · let T : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x
    have hT : Surjective T := hf.surjective hx
    obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod T hT
    apply exists_factor_of_regular_germ e hf.regular hx (hf.surjective hx) hg
    filter_upwards [hf.eq_zero,hz] with y hy hzy
    exact hzy ∘ hy.mp
  refine ⟨g / f,hg.div₀ hf.regular hx,?_⟩
  filter_upwards [hf.regular.continuousAt.eventually_ne hx] with y hy
  exact (div_mul_cancel₀ _ hy).symm

theorem associated (hg : IsRegularEquationAt E S g x) : LocallyAssociatedAt E f g x := by
  obtain ⟨u,hu,he⟩ := hf.divides hg.regular (hg.eq_zero.mono fun _ h ↦ h.mpr)
  obtain ⟨v,hv,he'⟩ := hg.divides hf.regular (hf.eq_zero.mono fun _ h ↦ h.mpr)
  refine ⟨u,hu,?_,he⟩
  have hprod : ∀ᶠ y in 𝓝 x, f y = v y * u y * f y := by
    filter_upwards [he,he'] with y hy hy'
    rw [mul_assoc,← hy,← hy']
  have ho : v x * u x = 1 :=
    LocallyAssociatedAt.unique_value hf.frequently_ne_zero
      (hv.continuousAt.mul hu.continuousAt) continuousAt_const hprod
      (Eventually.of_forall fun _ ↦ (one_mul _).symm)
  exact right_ne_zero_of_mul_eq_one ho

end IsRegularEquationAt

end ComplexGeometry
