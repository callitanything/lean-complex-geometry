module

import ComplexGeometry.Algebra.Lattice.Complex.LatticeTrace
import ComplexGeometry.Algebra.Lattice.Rotation.RootRealPart
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Orders of linear automorphisms of elliptic curves
-/

public section

namespace ComplexGeometry

private theorem finite_order_of_bounded_lattice_orbit
    (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (u : ℂˣ) (hu : ‖(u : ℂ)‖ ≤ 1)
    (hL : ∀ z ∈ L, (u : ℂ) * z ∈ L) : IsOfFinOrder u := by
  have hne : L ≠ ⊥ := by
    intro h
    have ht : Submodule.span ℝ (L : Set ℂ) = ⊤ := IsZLattice.span_top
    have hone : (1 : ℂ) ∈ Submodule.span ℝ (L : Set ℂ) := ht ▸ Submodule.mem_top
    rw [h] at hone
    simp at hone
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hclosed : IsClosed (L : Set ℂ) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hfinite : (Metric.closedBall (0 : ℂ) ‖v‖ ∩ (L : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hclosed
  have horbit (n : ℕ) : (u : ℂ) ^ n * v ∈ L := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      have h := hL _ ih
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have hbound (n : ℕ) : ‖(u : ℂ) ^ n * v‖ ≤ ‖v‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg v) (pow_le_one₀ (norm_nonneg _) hu)
  have hfiniteimage : ((fun z : ℂˣ ↦ (z : ℂ) * v) '' (Submonoid.powers u : Set ℂˣ)).Finite := by
    apply hfinite.subset
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := hz
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hbound n, by simpa using horbit n⟩
  have hpow : (Submonoid.powers u : Set ℂˣ).Finite :=
    hfiniteimage.of_finite_image (by
      intro a _ b _ hab
      apply Units.ext
      exact mul_right_cancel₀ hv0 hab)
  exact finite_powers.mp hpow

theorem orderOf_elliptic_unit (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℂ} (hc : c ≠ 0) (hL : ∀ z : ℂ, c * z ∈ L ↔ z ∈ L) :
    orderOf c = 1 ∨ orderOf c = 2 ∨ orderOf c = 3 ∨ orderOf c = 4 ∨ orderOf c = 6 := by
  classical
  let u : ℂˣ := Units.mk0 c hc
  have hfinite : IsOfFinOrder u := by
    by_cases hnorm : ‖c‖ ≤ 1
    · apply finite_order_of_bounded_lattice_orbit L u hnorm
      intro z hz
      exact (hL z).mpr hz
    · have hnorm' : ‖((u⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := by
        change ‖c⁻¹‖ ≤ 1
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hnorm))
      have hfinite' : IsOfFinOrder u⁻¹ := by
        apply finite_order_of_bounded_lattice_orbit L u⁻¹ hnorm'
        intro z hz
        change c⁻¹ * z ∈ L
        apply (hL (c⁻¹ * z)).mp
        simpa [mul_assoc, hc] using hz
      exact isOfFinOrder_inv_iff.mp hfinite'
  have horder : 0 < orderOf c := by
    change 0 < orderOf (u : ℂ)
    rw [orderOf_units]
    exact orderOf_pos_iff.mpr hfinite
  let A : ℂ →ₗ[ℂ] ℂ := c • LinearMap.id
  obtain ⟨q, hq⟩ := trace_rat_of_lattice L A (by
    intro z hz
    refine ⟨1, by decide, ?_⟩
    simpa [A, smul_eq_mul] using (hL z).mpr hz)
  have htrace : LinearMap.trace ℂ ℂ A = c := by
    simp [A, LinearMap.trace_id]
  apply order_of_primitive_root_rat_re horder (IsPrimitiveRoot.orderOf c)
  exact ⟨q, by simpa [htrace] using hq⟩

end ComplexGeometry
