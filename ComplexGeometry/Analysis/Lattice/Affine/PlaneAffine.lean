module

import ComplexGeometry.Analysis.Lattice.Affine.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import ComplexGeometry.Algebra.Lattice.Complex.LatticeTrace
import ComplexGeometry.Algebra.Lattice.Rotation.RootRealPart

/-!
# Lifts of isogenies and finite-order maps preserving commensurable lattices
-/

public section

namespace ComplexGeometry

theorem affine_of_plane_periods (L M : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {m : ℕ} (hm : 0 < m)
    (h : ∀ v ∈ L, ∀ z, f (z + m • v) - f z ∈ M) :
    ∃ c : ℂ, (∀ z, f z = c * z + f 0) ∧ ∀ v ∈ L, m • (c * v) ∈ M := by
  obtain ⟨he, hL⟩ := affine_of_lattice_periods_to L M hf.contDiff hm h
  let c := fderiv ℂ f 0 1
  have hc (z : ℂ) : fderiv ℂ f 0 z = c * z := by
    calc
      _ = fderiv ℂ f 0 (z • (1 : ℂ)) := by simp [smul_eq_mul]
      _ = c * z := by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hc] at he hL
  exact ⟨c, he, hL⟩

theorem orderOf_commensurating_rotation (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ℂ}
    (hc : IsOfFinOrder c) {m : ℕ} (hm : 0 < m)
    (h : ∀ v ∈ L, m • (c * v) ∈ L) :
    orderOf c = 1 ∨ orderOf c = 2 ∨ orderOf c = 3 ∨ orderOf c = 4 ∨ orderOf c = 6 := by
  let A : ℂ →ₗ[ℂ] ℂ := c • LinearMap.id
  obtain ⟨q, hq⟩ := trace_rat_of_lattice L A (fun v hv ↦ ⟨m, hm, h v hv⟩)
  have htrace : LinearMap.trace ℂ ℂ A = c := by simp [A, LinearMap.trace_id]
  exact order_of_primitive_root_rat_re (orderOf_pos_iff.mpr hc) (IsPrimitiveRoot.orderOf _)
    ⟨q, by simpa [htrace] using hq⟩

end ComplexGeometry
