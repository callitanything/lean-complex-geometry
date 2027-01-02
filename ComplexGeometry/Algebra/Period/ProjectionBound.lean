module

public import Mathlib.Analysis.Complex.Liouville
public import ComplexGeometry.Algebra.Period.Area
import ComplexGeometry.Algebra.Period.AreaSign

/-!
# Uniform control of a nonnegative vector by its projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}
variable {J : Type} [Fintype J]

/-- A projection whose kernel is negative is bounded below on the
entire closed nonnegative cone. -/
theorem exists_bound (P : (I → ℂ) →L[ℂ] (J → ℂ))
    (hp : ∀ v, P v = 0 → 0 ≤ periodArea Q v → v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, 0 ≤ periodArea Q v → ‖v‖ ≤ c * ‖P v‖ := by
  let S := Metric.sphere (0 : I → ℂ) 1 ∩ {v | 0 ≤ periodArea Q v}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (continuous_periodArea Q))
  obtain ⟨ε,hε,he⟩ := hs.exists_forall_le' P.continuous.norm.continuousOn
    (a := 0) (by
      rintro v ⟨hv,hv'⟩
      apply norm_pos_iff.mpr
      intro h
      simp [hp v h hv'] at hv)
  refine ⟨ε⁻¹,inv_pos.mpr hε,fun v hv ↦ ?_⟩
  by_cases hz : v = 0
  · simp [hz]
  have hmem : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ S := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    · rw [Set.mem_ofPred_eq,periodArea_real_smul]
      exact mul_nonneg (sq_nonneg _) hv
  have h := he _ hmem
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),le_inv_mul_iff₀ (norm_pos_iff.mpr hz),
    mul_comm] at h
  exact (le_inv_mul_iff₀ hε).mpr h

end ComplexGeometry.PeriodKernel
