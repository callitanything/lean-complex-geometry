module

import ComplexGeometry.Algebra.Lattice.Complex.AreaPairing
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import ComplexGeometry.Analysis.Lattice.Affine.Basic

/-!
# Entire functions with affine increments along a lattice
-/

public section

namespace ComplexGeometry

/-- Commuting the two translations forces the conjugate-linear coefficient
of the increments to vanish. -/
theorem affine_of_conjugate_increments (L : Submodule ℤ ℂ) [DiscreteTopology L]
    [IsZLattice ℝ L] {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (h : ∀ u ∈ L, ∃ b : ℂ, ∀ z : ℂ,
      f (z + n • u) = f z + (c * star (n • u) * z + b)) :
    c = 0 ∧ ∃ a : ℂ, ∀ z : ℂ, f z = a * z + f 0 := by
  classical
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasisOfFinrankEq ℤ L
    (show Module.finrank ℤ L = 2 by rw [ZLattice.rank ℝ L, Complex.finrank_real_complex])
  let U : ℂ := n • (b 0 : ℂ)
  let V : ℂ := n • (b 1 : ℂ)
  obtain ⟨s, hs⟩ := h (b 0) (b 0).property
  obtain ⟨t, ht⟩ := h (b 1) (b 1).property
  have hs0 : f U = f 0 + s := by simpa [U] using hs 0
  have ht0 : f V = f 0 + t := by simpa [V] using ht 0
  have hsV : f (V + U) = f V + (c * star U * V + s) := by simpa [U, V] using hs V
  have htU : f (U + V) = f U + (c * star V * U + t) := by simpa [U, V] using ht U
  have hcross : c * (star U * V - star V * U) = 0 := by
    rw [add_comm V U] at hsV
    linear_combination -hsV + htU + hs0 - ht0
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have harea : star U * V - star V * U ≠ 0 := by
    have he : star U * V - star V * U =
        (n : ℂ) ^ 2 * (star (b 0 : ℂ) * (b 1 : ℂ) - star (b 1 : ℂ) * (b 0 : ℂ)) := by
      simp only [U, V, nsmul_eq_mul, star_mul, star_natCast]
      ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hnC) (area_ne_zero_basis b)
  have hc : c = 0 := (mul_eq_zero.mp hcross).resolve_right harea
  refine ⟨hc, ?_⟩
  have hinc (v : ℂ) (hv : v ∈ L) (z : ℂ) :
      f (z + n • v) - f z = f (n • v) - f 0 := by
    obtain ⟨t, ht⟩ := h v hv
    simp only [hc, zero_mul, zero_add] at ht
    rw [ht z, ← zero_add (n • v), ht 0]
    simp
  have hfaff := affine_of_constant_increments L hf.contDiff hn hinc
  refine ⟨fderiv ℂ f 0 1, ?_⟩
  intro z
  rw [hfaff z]
  congr 1
  calc
    fderiv ℂ f 0 z = fderiv ℂ f 0 (z • (1 : ℂ)) := by simp [smul_eq_mul]
    _ = fderiv ℂ f 0 1 * z := by rw [map_smul, smul_eq_mul, mul_comm]

end ComplexGeometry
