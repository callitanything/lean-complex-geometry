module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic

/-!
# A bidisc as a linearly rescaled ball
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

def bidisc (r R : ℝ) : Set (ℂ × ℂ) := ball 0 r ×ˢ ball 0 R

theorem isOpen_bidisc (r R : ℝ) : IsOpen (bidisc r R) := isOpen_ball.prod isOpen_ball

theorem mem_bidisc {p : ℂ × ℂ} {r R : ℝ} :
    p ∈ bidisc r R ↔ ‖p.1‖ < r ∧ ‖p.2‖ < R := by
  simp [bidisc]

variable {r R : ℝ} (hr : 0 < r) (hR : 0 < R)

def bidiscScale : (Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  ((LinearEquiv.finTwoArrow ℂ ℂ).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ r (ofReal_ne_zero.mpr hr.ne')).prodCongr
      (LinearEquiv.smulOfNeZero ℂ ℂ R (ofReal_ne_zero.mpr hR.ne')))).toContinuousLinearEquiv

theorem bidiscScale_mem (x : Fin 2 → ℂ) :
    bidiscScale hr hR x ∈ bidisc r R ↔ x ∈ ball 0 1 := by
  rw [mem_bidisc,mem_ball_zero_iff,pi_norm_lt_iff zero_lt_one]
  change ‖(r : ℂ) * x 0‖ < r ∧ ‖(R : ℂ) * x 1‖ < R ↔ _
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hR.le,mul_lt_iff_lt_one_right hr,mul_lt_iff_lt_one_right hR]
  exact ⟨fun h i ↦ by fin_cases i <;> first | exact h.1 | exact h.2,
    fun h ↦ ⟨h 0,h 1⟩⟩

end ComplexGeometry
