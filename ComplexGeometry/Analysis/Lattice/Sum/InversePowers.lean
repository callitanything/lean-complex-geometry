module

public import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair

/-!
# Inverse power sums indexed by a plane lattice
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry



/-- The same convention at zero as in `PeriodPair.G`. For positive
weight the zero term is zero. No choice of basis enters the definition. -/
def latticeSum (L : Submodule ℤ ℂ) (k : ℕ) : ℂ := ∑' z : L, (z.val ^ k)⁻¹

theorem latticeSum_eq_G (P : PeriodPair) (k : ℕ) : latticeSum P.lattice k = P.G k := rfl

theorem summable_lattice_norm (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk : 2 < k) : Summable (fun z : L ↦ ‖(z.val ^ k)⁻¹‖) := by
  simp only [norm_inv,norm_pow,← inv_pow]
  exact ZLattice.summable_norm_pow_inv L k (by rw [ZLattice.rank ℝ L,Complex.finrank_real_complex]; exact hk)

theorem latticeSum_scale {L M : Submodule ℤ ℂ} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, a * z ∈ M ↔ z ∈ L) (k : ℕ) :
    latticeSum M k = (a ^ k)⁻¹ * latticeSum L k := by
  let e : L ≃ M :=
    { toFun := fun z ↦ ⟨a * z.val,(h _).mpr z.property⟩
      invFun := fun w ↦ ⟨a⁻¹ * w.val,(h _).mp (by rw [mul_inv_cancel_left₀ ha]; exact w.property)⟩
      left_inv := fun z ↦ Subtype.ext (inv_mul_cancel_left₀ ha _)
      right_inv := fun w ↦ Subtype.ext (mul_inv_cancel_left₀ ha _) }
  rw [latticeSum,latticeSum,← e.tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro z
  change ((a * z.val) ^ k)⁻¹ = _
  rw [mul_pow,mul_inv]

theorem latticeSum_pair (P : PeriodPair) (k : ℕ) :
    latticeSum P.lattice k =
      ∑' z : ℤ × ℤ, ((z.1 * P.ω₁ + z.2 * P.ω₂) ^ k)⁻¹ := by
  rw [latticeSum,← P.latticeEquivProd.symm.toEquiv.tsum_eq]
  exact tsum_congr fun z ↦ by simp [P.latticeEquiv_symm_apply z]

theorem summable_pair_norm (P : PeriodPair) {k : ℕ} (hk : 2 < k) :
    Summable (fun z : ℤ × ℤ ↦ ‖z.1 * P.ω₁ + z.2 * P.ω₂‖⁻¹ ^ k) := by
  have h := (P.latticeEquivProd.symm.toEquiv.summable_iff).mpr (summable_lattice_norm P.lattice hk)
  simpa only [comp_def,LinearEquiv.coe_toEquiv,P.latticeEquiv_symm_apply,
    norm_inv,norm_pow,inv_pow] using h

end ComplexGeometry
