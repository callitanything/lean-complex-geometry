module

public import ComplexGeometry.Surface.Inoue.Group.CubicPower
public import ComplexGeometry.Surface.Inoue.Group.IntegralMatrixPower
public import ComplexGeometry.Surface.Inoue.Group.Matrix

/-!
# The lattice of an iterated translation presentation
-/

@[expose] public noncomputable section

namespace ComplexGeometry.InoueMatrix

variable (d : InoueMatrix) (n : ℕ) (hn : 0 < n)

def power : InoueMatrix where
  M := d.M ^ n
  det := by rw [Matrix.det_pow, d.det, one_pow]
  a := d.a ^ n
  b := d.b ^ n
  u := d.u
  v := d.v
  expands := one_lt_pow₀ d.expands hn.ne'
  nonreal := d.nonreal_pow hn
  real_ne := d.real_ne
  complex_ne := d.complex_ne
  real_eigen := integral_matrix_pow_eigen d.M d.u d.real_eigen n
  complex_eigen := integral_matrix_pow_eigen d.M d.v d.complex_eigen n

theorem power_level : (d.power n hn).data.extension.level = d.data.extension.level := by
  rw [level_eq, level_eq]
  rfl

theorem power_step : (d.power n hn).data.extension.step = d.data.extension.step ^ n := by
  have h (k : ℕ) : (d.data.step ^ k).b = 0 ∧ (d.data.step ^ k).s = 0 ∧
      (d.data.step ^ k).t = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp [pow_succ, ih.1, ih.2.1, ih.2.2, show d.data.step.b = 0 by rfl,
        show d.data.step.s = 0 by rfl, show d.data.step.t = 0 by rfl]
  exact UpperAffine.ext (UpperAffine.pow_a d.data.step n).symm (h n).1.symm
    (UpperAffine.pow_r d.data.step n).symm (h n).2.1.symm (h n).2.2.symm

end ComplexGeometry.InoueMatrix
