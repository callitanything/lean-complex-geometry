module

import ComplexGeometry.Algebra.Lattice.Complex.AreaPairing
import ComplexGeometry.Algebra.GroupExtension.Central.SymmetricCocycle
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Affine representatives of two-cocycles on a plane lattice

The skew part of the cocycle determines the coefficient. Subtracting
the corresponding conjugate product leaves a symmetric coboundary.
-/

public section

namespace ComplexGeometry

variable {B : Submodule ℤ ℂ} [DiscreteTopology B] [IsZLattice ℝ B]

theorem exists_affine_representative (k : B → B → ℂ)
    (hk : ∀ u v w, k u v + k (u + v) w = k v w + k u (v + w)) :
    ∃ (c : ℂ) (q : B → ℂ), ∀ u v, k u v =
      c * star (u : ℂ) * (v : ℂ) + q u + q v - q (u + v) := by
  let p := fun u v : B ↦ k u v - k v u
  have hp (u v w : B) : p (u + v) w = p u w + p v w := by
    have h₁ := hk u v w
    have h₂ := hk w u v
    have h₃ := hk u w v
    rw [add_comm w u] at h₂
    rw [add_comm w v] at h₃
    unfold p
    linear_combination h₁ + h₂ - h₃
  obtain ⟨c, hc⟩ := exists_area_coefficient p hp (by intros; unfold p; ring)
  let r := fun u v : B ↦ k u v - c * star (u : ℂ) * (v : ℂ)
  have hr (u v w : B) : r u v + r (u + v) w = r v w + r u (v + w) := by
    simp only [r, Submodule.coe_add, star_add]
    linear_combination hk u v w
  have hs (u v : B) : r u v = r v u := by
    have h := hc u v
    unfold p at h
    unfold r
    linear_combination h
  have : Module.Free ℤ B := ZLattice.module_free ℝ B
  obtain ⟨q, hq⟩ := exists_symmetric_primitive r hr hs
  refine ⟨c, q, fun u v ↦ ?_⟩
  have h := hq u v
  unfold r at h
  linear_combination h

end ComplexGeometry
