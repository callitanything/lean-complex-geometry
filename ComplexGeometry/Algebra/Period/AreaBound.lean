module

public import Mathlib.Analysis.Real.Sqrt
public import ComplexGeometry.Algebra.Period.Area
import ComplexGeometry.Algebra.Period.AreaSign
import Mathlib.Tactic.Positivity.Finset

/-!
# Bounding period coefficients of a fixed absolute area
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}
  {A : (I → ℂ) →L[ℂ] (J → ℂ)}
  (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)

omit [Fintype J] in
include hn in
theorem exists_level_bound (z : I → ℂ) :
    ∃ C : ℝ, ∀ v, A v = 0 → |periodArea Q v| = |periodArea Q z| → ‖v‖ ≤ C := by
  let S := Metric.sphere (0 : I → ℂ) 1 ∩ {v | A v = 0}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq A.continuous continuous_const)
  obtain ⟨ε,hε,he⟩ := hs.exists_forall_le' (continuous_periodArea Q).abs.continuousOn
    (a := 0) (by
      rintro v ⟨hv,hv'⟩
      exact abs_pos.mpr (hn v hv' (by rintro rfl; simp at hv)))
  refine ⟨Real.sqrt (|periodArea Q z| / ε),fun v hv ha ↦ ?_⟩
  by_cases hz : v = 0
  · rw [hz,norm_zero]
    exact Real.sqrt_nonneg _
  have hp := norm_pos_iff.mpr hz
  have hmem : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ S := by
    refine ⟨?_,by simp [hv]⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have h := he _ hmem
  rw [periodArea_real_smul, abs_mul, abs_of_nonneg (sq_nonneg _), ha,
    inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos hp)] at h
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hε).mpr h)

end ComplexGeometry.PeriodKernel
