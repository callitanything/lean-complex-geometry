module

import ComplexGeometry.Surface.EllipticBundle.GlobalShear
import ComplexGeometry.Surface.EllipticBundle.Period.SkewPeriods
public import ComplexGeometry.Surface.EllipticBundle.FiberOrigin
public import ComplexGeometry.Surface.TorusCover.TorusRecognition

/-!
# The complex torus underlying a topologically split elliptic bundle

The product presentation here is continuous and need only be holomorphic
after a local change of fiber origin. A simultaneous correction changes the
product periods to skew periods and makes the projection holomorphic.
-/

public section

open Function Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem isComplexTorus_of_product_periods (j : E ≃L[ℂ] ℂ × ℂ)
    (B F : Submodule ℤ ℂ) [DiscreteTopology B] [DiscreteTopology F]
    [IsZLattice ℝ B] [IsZLattice ℝ F] {P : ℂ × ℂ → Y} (hs : Surjective P)
    (h : ∀ x, ∃ b, ∀ᶠ z in 𝓝 x, IsFiberOrigin P j z b)
    (he : ∀ x y, P x = P y ↔ x.1 - y.1 ∈ B ∧ x.2 - y.2 ∈ F) :
    IsComplexTorus E Y := by
  have ht (u : ℂ) (hu : u ∈ B) : ∃ c : ℂ → ℂ, Differentiable ℂ c ∧
      ∀ z w : ℂ, P (z + u, w + c z) = P (z, w) := by
    exact ⟨fun _ ↦ 0, differentiable_const _, fun z w ↦ (he _ _).mpr (by simp [hu])⟩
  obtain ⟨v, L, _, hp, hd⟩ := exists_global_shear B h ht
  let e := shear j (fun z ↦ v z + L z)
  apply isComplexTorus_of_skew_periods j B F L hd (hs.comp e.symm.surjective)
  intro x y
  simp only [comp_apply, he, shear, Equiv.coe_fn_symm_mk, map_sub]
  refine and_congr_right fun hxy ↦ ?_
  have hv : v (j x).1 = v (j y).1 := by
    simpa using hp ⟨_, hxy⟩ (j y).1
  rw [hv]
  ring_nf

end ComplexGeometry
