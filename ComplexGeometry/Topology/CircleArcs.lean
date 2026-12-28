module

public import TauCeti.Topology.Circle.Degree
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The two halves of the positively parametrized circle
-/

@[expose] public noncomputable section

open Metric Real
open scoped unitInterval

namespace ComplexGeometry.Singular

/-- The pole removed from the first member of the cover. -/
def northPole : Circle := ⟨Complex.orthonormalBasisOneI (Fin.last 1), by
  change Complex.orthonormalBasisOneI _ ∈ sphere (0 : ℂ) 1
  simp⟩

theorem coe_northPole : (northPole : ℂ) = Complex.I := by
  change Complex.orthonormalBasisOneI (Fin.last 1) = _
  rw [Complex.coe_orthonormalBasisOneI]
  rfl

theorem exp_half_turn : Circle.exp π = -1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- Counterclockwise from one to minus one. -/
def upperArc : Path (1 : Circle) (-1) where
  toFun t := Circle.exp (π * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [exp_half_turn]

/-- Counterclockwise from minus one to one. -/
def lowerArc : Path (-1 : Circle) 1 where
  toFun t := -upperArc t
  continuous_toFun := upperArc.continuous.neg
  source' := by simp
  target' := by simp

theorem upperArc_im_nonneg (t : I) : 0 ≤ (upperArc t : ℂ).im := by
  change 0 ≤ (Circle.exp (π * (t : ℝ)) : ℂ).im
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.property.2)

theorem upperArc_ne (t : I) : upperArc t ≠ -northPole := by
  intro h
  have ht := upperArc_im_nonneg t
  rw [h, Circle.coe_neg, coe_northPole, Complex.neg_im] at ht
  exact not_le.mpr (neg_neg_of_pos zero_lt_one) (show (0 : ℝ) ≤ -1 from ht)

theorem lowerArc_ne (t : I) : lowerArc t ≠ northPole := fun h ↦
  upperArc_ne t (neg_eq_iff_eq_neg.mp h)

theorem expLoop_eq_upperArc_trans_lowerArc :
    Circle.expLoop = upperArc.trans lowerArc := by
  apply Path.ext
  funext t
  rw [Circle.expLoop_apply, Path.trans_apply]
  split
  · change Circle.exp _ = Circle.exp (π * (2 * (t : ℝ)))
    congr 1
    ring
  · change Circle.exp _ = -Circle.exp (π * (2 * (t : ℝ) - 1))
    rw [show 2 * π * (t : ℝ) = π + π * (2 * (t : ℝ) - 1) by ring,
      Circle.exp_add, exp_half_turn, neg_one_mul]

end ComplexGeometry.Singular
