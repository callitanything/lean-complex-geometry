module

import ComplexGeometry.Algebra.Lattice.Complex.LatticeFunctionals
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Vanishing of a character invariant under a rotation on a sublattice
-/

public section

namespace ComplexGeometry

theorem eq_zero_of_rotated_sublattice (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℂ} (hc : c ≠ 1) {m : ℕ} (hm : 0 < m) (φ : L →+ ℝ)
    (h : ∀ v : L, ∃ w : L, w.val = c * (m • v.val) ∧ φ w = m • φ v) :
    φ = 0 := by
  obtain ⟨u, hu⟩ := (latticeRestriction_bijective L).surjective φ
  let A := LinearMap.mulLeft ℝ c
  have ha : u.comp A = u := by
    apply (latticeRestriction_bijective L).injective
    apply AddMonoidHom.ext
    intro v
    obtain ⟨w, hw, hφ⟩ := h v
    have he : u (c * (m • v.val)) = m • u v.val := by
      rw [← hw]
      change latticeRestriction L u w = m • latticeRestriction L u v
      rw [hu]
      exact hφ
    change u (c * v.val) = u v.val
    apply nsmul_right_injective (Nat.ne_of_gt hm)
    have he' : c * (m • v.val) = m • (c * v.val) := by
      simp only [nsmul_eq_mul]
      ring
    rw [he', map_nsmul] at he
    exact he
  have hz : u = 0 := by
    apply LinearMap.ext
    intro z
    let x := z / (c - 1)
    have hx : c * x - x = z := by
      simpa only [sub_mul, one_mul] using mul_div_cancel₀ z (sub_ne_zero.mpr hc)
    change u z = 0
    rw [← hx, map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun ha x)
  rw [hz, map_zero] at hu
  exact hu.symm

end ComplexGeometry
