module

public import ComplexGeometry.Analysis.Lattice.Sum.SquarePeriodIndex
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers

/-!
# A uniform bound for inverse power sums without a choice of basis
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry



theorem norm_index_period_le {δ : ℝ} (hδ : 0 < δ) {L : Submodule ℤ ℂ}
    (hs : ∀ t ∈ L, t ≠ 0 → δ ≤ ‖t‖) (z : L) :
    ‖squarePeriod (squarePeriodIndex (2 / δ) z.val)‖ ≤ (6 / δ) * ‖z.val‖ := by
  by_cases hz : z.val = 0
  · simp [hz]
  have hd := mul_le_mul_of_nonneg_left (hs _ z.property hz) (show 0 ≤ 2 / δ by positivity)
  rw [div_mul_cancel₀ _ hδ.ne'] at hd
  refine (norm_squarePeriodIndex_le (show 0 ≤ 2 / δ by positivity) z.val).trans ?_
  rw [show (6 : ℝ) / δ = 3 * (2 / δ) by ring]
  linarith

theorem exists_latticeSum_bound {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 2 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Submodule ℤ ℂ,
      (∀ t ∈ L, t ≠ 0 → δ ≤ ‖t‖) → ‖latticeSum L k‖ ≤ C := by
  let g := fun n : ℤ × ℤ ↦ (6 / δ) ^ k * ‖squarePeriod n‖⁻¹ ^ k
  have hg : Summable g := (summable_norm_squarePeriod hk).mul_left _
  have hpos (n : ℤ × ℤ) : 0 ≤ g n := by unfold g; positivity
  refine ⟨∑' n, g n,tsum_nonneg hpos,?_⟩
  intro L hs
  let i : L → ℤ × ℤ := fun z ↦ squarePeriodIndex (2 / δ) z.val
  have hi : Injective i := injective_squarePeriodIndex hδ hs
  have hle (z : L) : ‖(z.val ^ k)⁻¹‖ ≤ g (i z) := by
    refine norm_inverse_power_le (by positivity) (norm_index_period_le hδ hs z) ?_ k
    intro hz
    have h₀ : i 0 = 0 := squarePeriodIndex_zero _
    exact congrArg Subtype.val (hi ((squarePeriod_eq_zero.mp hz).trans h₀.symm))
  have hf : Summable (fun z : L ↦ ‖(z.val ^ k)⁻¹‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hg.comp_injective hi)
  exact (norm_tsum_le_tsum_norm hf).trans
    (hf.tsum_le_tsum_of_inj i hi (fun n _ ↦ hpos n) hle hg)

end ComplexGeometry
