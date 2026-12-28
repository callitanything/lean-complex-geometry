module

public import ComplexGeometry.Surface.Inoue.Group.Action
public import ComplexGeometry.Surface.Inoue.Group.IntegralMatrixPower

/-!
# Iterating the shear conjugation and recovering the central offsets
-/

@[expose] public noncomputable section

open Function Matrix

namespace ComplexGeometry.InoueNMatrix

open ShearLattice UpperAffine

variable (d : InoueNMatrix)

theorem step_pow_s (n : ℕ) : (d.step ^ n).s = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, show d.step.s = 0 by rfl]

theorem step_pow_b (n : ℕ) : (d.step ^ n).b = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, show d.step.b = 0 by rfl]

theorem step_pow_t (n : ℕ) (ht : d.t = 0) : (d.step ^ n).t = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, show d.step.b = 0 by rfl, show d.step.t = 0 from ht]

theorem iterate_axis (n : ℕ) (i : Fin 2) :
    d.action^[n] (axis i 1) = (d.N ^ n) i := by
  induction n with
  | zero =>
    funext j
    fin_cases i <;> fin_cases j <;> simp [axis]
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    funext j
    simp [action, Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_step_pow_period (n : ℕ) (l : Fin 2 → ℤ) (k : ℤ) :
    ∃ m : ℤ, d.step ^ n * (d.lattice.period l k).val =
      (d.lattice.period (d.action^[n] l) m).val * d.step ^ n := by
  induction n with
  | zero => exact ⟨k, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    let y := d.transform (d.action^[n] l) m
    refine ⟨d.lattice.central y, ?_⟩
    have hy : d.step * (d.lattice.period (d.action^[n] l) m).val = y.val * d.step :=
      mul_inv_eq_iff_eq_mul.mp (d.conj_period _ _)
    have hi : d.lattice.index y = d.action (d.action^[n] l) := d.transform_index _ _
    rw [pow_succ', mul_assoc, hm, ← mul_assoc, hy, mul_assoc,
      iterate_succ_apply', ← hi, d.lattice.period_index]

theorem exists_step_pow_generator (n : ℕ) (i : Fin 2) :
    ∃ m : ℤ, d.step ^ n * (d.lattice.generator i).val =
      (d.lattice.period ((d.N ^ n) i) m).val * d.step ^ n := by
  rw [← d.iterate_axis]
  exact d.exists_step_pow_period n _ _

def centralPower (n : ℕ) (i : Fin 2) : ℤ := (d.exists_step_pow_generator n i).choose

theorem step_pow_offset (n : ℕ) (i : Fin 2) :
    (d.N ^ n).det * d.c i =
      d.lattice.offset (ShearLattice.cast ((d.N ^ n) i)) + d.centralPower n i * d.D := by
  have hg : d.step ^ n * (d.lattice.generator i).val =
      (d.lattice.period ((d.N ^ n) i) (d.centralPower n i)).val * d.step ^ n :=
    (d.exists_step_pow_generator n i).choose_spec
  rw [d.generator_eq] at hg
  have ht := congrArg UpperAffine.t hg
  simp only [mul_t, d.step_pow_s, d.step_pow_b, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, pow_r,
    period, element, shift, one_mul] at ht
  rw [Matrix.det_pow]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_pow, Int.cast_pow]
  push_cast at ht
  rw [add_comm (d.step ^ n).t] at ht
  exact add_right_cancel ht

end ComplexGeometry.InoueNMatrix
