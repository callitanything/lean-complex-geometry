module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Three power vectors in a real and a complex coordinate
-/

public section

namespace ComplexGeometry

theorem linearIndependent_cubic_powers (a : ℝ) {b : ℂ} (hb : b.im ≠ 0) :
    LinearIndependent ℝ ![((1 : ℝ), (1 : ℂ)), (a, b), (a ^ 2, b ^ 2)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg (fun z : ℝ × ℂ => z.2.re) hc
  have h3 := congrArg (fun z : ℝ × ℂ => z.2.im) hc
  simp [Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
    pow_two] at h1 h2 h3
  have hyz : c 1 + 2 * b.re * c 2 = 0 := by
    have hh : b.im * (c 1 + 2 * b.re * c 2) = 0 := by nlinarith [h3]
    exact (mul_eq_zero.mp hh).resolve_left hb
  have hz : c 2 = 0 := by
    have hpos : 0 < (a - b.re) ^ 2 + b.im ^ 2 := by positivity
    have hyzm : (a - b.re) * (c 1 + 2 * b.re * c 2) = 0 := by rw [hyz, mul_zero]
    have hh : ((a - b.re) ^ 2 + b.im ^ 2) * c 2 = 0 := by
      nlinarith [h1, h2, hyzm]
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hpos)
  have hy : c 1 = 0 := by
    rw [hz] at h3
    exact (mul_eq_zero.mp (by nlinarith : c 1 * b.im = 0)).resolve_right hb
  have hx : c 0 = 0 := by rw [hy, hz] at h1; simpa using h1
  fin_cases i <;> assumption

end ComplexGeometry
