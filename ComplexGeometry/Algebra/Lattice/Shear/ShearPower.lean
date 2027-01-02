module

public import ComplexGeometry.Surface.Inoue.Group.Powers
public import ComplexGeometry.Surface.Inoue.Group.IntegralMatrixPower
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# The matrix data of the covers given by powers of the expanding generator
-/

@[expose] public noncomputable section

open Matrix

namespace ComplexGeometry.InoueNMatrix

variable (d : InoueNMatrix) (n : ℕ) (hn : 0 < n)

def power : InoueNMatrix where
  N := d.N ^ n
  det := by rw [det_pow]; exact Int.isUnit_iff.mp (d.unimodular.pow _)
  a := d.a ^ n
  u := d.u
  v := d.v
  expands := one_lt_pow₀ d.expands hn.ne'
  u_ne := d.u_ne
  v_ne := d.v_ne
  eigen_u := integral_matrix_pow_eigen d.N d.u d.eigen_u n
  eigen_v := by
    intro i
    rw [integral_matrix_pow_eigen d.N d.v d.eigen_v, div_pow, det_pow, Int.cast_pow]
  p := d.centralPower n
  r := d.r
  twist := d.twist
  t := (d.step ^ n).t
  minus := by
    intro h
    apply d.step_pow_t
    apply d.minus
    rcases d.det with h'|h'
    · rw [det_pow, h', one_pow] at h
      norm_num at h
    exact h'

theorem power_c : (d.power n hn).c = d.c := by
  symm
  apply (d.power n hn).offsets_unique
  intro i
  change (d.N ^ n).det * d.c i =
    (∑ j, ((d.N ^ n) i j : ℝ) * d.c j) + (d.power n hn).rhs i
  rw [d.step_pow_offset]
  simp [power, rhs, Fin.sum_univ_two, ShearLattice.offset, ShearLattice.quadratic,
    ShearLattice.cast, lattice, D, add_assoc]

theorem power_lattice : (d.power n hn).lattice = d.lattice := by
  unfold lattice
  rw [d.power_c]
  rfl

theorem power_step : (d.power n hn).step = d.step ^ n := by
  apply UpperAffine.ext
  · exact (UpperAffine.pow_a d.step n).symm
  · exact (d.step_pow_b n).symm
  · change (((d.N ^ n).det : ℤ) : ℂ) = _
    rw [det_pow, Int.cast_pow, UpperAffine.pow_r]
    rfl
  · exact (d.step_pow_s n).symm
  rfl

end ComplexGeometry.InoueNMatrix
