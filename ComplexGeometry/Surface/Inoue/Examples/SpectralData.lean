module

public import ComplexGeometry.Surface.Inoue.Action.Cubic
public import ComplexGeometry.Surface.Inoue.Group.ComplexEigenbasis
public import ComplexGeometry.Surface.Inoue.Group.NMatrix
import ComplexGeometry.Surface.Inoue.Group.CubicPeriods

/-!
# Explicit spectral data for the three constructions
-/

@[expose] public noncomputable section

open Matrix

namespace ComplexGeometry

theorem InoueMatrix.exists_cubic : ∃ d : InoueMatrix, d.M = InoueMData.cubicMatrix := by
  obtain ⟨a, b, ha, hb, _, ha', hb'⟩ := exists_cubic_multipliers
  refine ⟨⟨InoueMData.cubicMatrix, InoueMData.det_cubicMatrix, a, b,
    ![1, a, a ^ 2], ![1, b, b ^ 2], ha, hb, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun h ↦ one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0)
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, InoueMData.cubicMatrix, ← pow_succ', ha', add_comm]
    ring
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three, InoueMData.cubicMatrix, ← pow_succ', hb', add_comm]
  ring

namespace InoueNMatrix

/-- The square of the matrix in the negative example. The parameters
of the central relations and the complex translation are arbitrary. -/
def positiveExample (p : Fin 2 → ℤ) (r : ℤ) (hr : r ≠ 0) (t : ℂ) : InoueNMatrix where
  N := !![3, 2; 4, 3]
  det := Or.inl (by norm_num [det_fin_two])
  a := 3 + 2 * Real.sqrt 2
  u := ![1, Real.sqrt 2]
  v := ![1, -Real.sqrt 2]
  expands := by linarith [Real.sqrt_nonneg 2]
  u_ne h := one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  v_ne h := one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  eigen_u i := by
    fin_cases i <;> norm_num [Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  eigen_v i := by
    have hx : (1 : ℝ) / (3 + 2 * Real.sqrt 2) = 3 - 2 * Real.sqrt 2 := by
      apply (div_eq_iff (by positivity : (3 + 2 * Real.sqrt 2) ≠ 0)).mpr
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases i <;> rw [Fin.sum_univ_two] <;>
      norm_num [det_fin_two, ← one_div, hx] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  p := p
  r := r
  twist := hr
  t := t
  minus := by norm_num [det_fin_two]

def negativeExample (p : Fin 2 → ℤ) (r : ℤ) (hr : r ≠ 0) : InoueNMatrix where
  N := !![1, 1; 2, 1]
  det := Or.inr (by norm_num [det_fin_two])
  a := 1 + Real.sqrt 2
  u := ![1, Real.sqrt 2]
  v := ![1, -Real.sqrt 2]
  expands := by simp
  u_ne h := one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  v_ne h := one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  eigen_u i := by
    fin_cases i <;> norm_num [Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  eigen_v i := by
    have hx : (1 : ℝ) / (1 + Real.sqrt 2) = Real.sqrt 2 - 1 := by
      apply (div_eq_iff (by positivity : (1 + Real.sqrt 2) ≠ 0)).mpr
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases i <;> norm_num [Fin.sum_univ_two, det_fin_two, neg_div, ← one_div, hx] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  p := p
  r := r
  twist := hr
  t := 0
  minus _ := rfl

end InoueNMatrix

end ComplexGeometry
