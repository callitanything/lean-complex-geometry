module

public import ComplexGeometry.Surface.Inoue.Group.NMatrix
import ComplexGeometry.Algebra.Lattice.Shear.ShearGeneration
public import ComplexGeometry.Algebra.Lattice.Shear.ShearGenerators

/-!
# Conjugation by the expanding generator in the two shear families
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InoueNMatrix

open ShearLattice UpperAffine

variable (d : InoueNMatrix)

def step := scale d.a d.N.det d.t d.pos (by exact_mod_cast d.unimodular.ne_zero)

theorem generator_eq (i : Fin 2) :
    (d.lattice.generator i).val = shift (d.u i) (d.v i) (d.c i) := by
  fin_cases i <;> simp [generator, period, element, base, ShearLattice.slope, offset, quadratic,
    lattice, ShearLattice.cast, axis]

theorem center_eq : d.lattice.center.val = shift 0 0 d.D := by
  simp [ShearLattice.center, period, element, base, ShearLattice.slope, offset, quadratic, lattice,
    ShearLattice.cast]

theorem center_pow_eq (n : ℤ) :
    (d.lattice.center ^ n).val = shift 0 0 ((n : ℝ) * d.D : ℝ) := by
  rw [d.lattice.center_zpow]
  simp [period, element, base, ShearLattice.slope, offset, quadratic, lattice, ShearLattice.cast]

theorem base_row (i : Fin 2) : d.lattice.base (ShearLattice.cast (d.N i)) = d.a * d.u i := by
  simpa [Fin.sum_univ_two, lattice, base, ShearLattice.cast] using d.eigen_u i

theorem slope_row (i : Fin 2) :
    d.lattice.slope (ShearLattice.cast (d.N i)) = d.N.det / d.a * d.v i := by
  simpa [Fin.sum_univ_two, lattice, ShearLattice.slope, ShearLattice.cast] using d.eigen_v i

theorem offset_row (i : Fin 2) :
    d.lattice.offset (ShearLattice.cast (d.N i)) + d.p i * d.lattice.D = d.N.det * d.c i := by
  rw [d.offsets, Fin.sum_univ_two]
  simp [rhs, lattice, offset, quadratic, ShearLattice.cast, add_assoc]

theorem step_generator (i : Fin 2) :
    d.step * (d.lattice.generator i).val =
      (d.lattice.period (d.N i) (d.p i)).val * d.step := by
  rw [d.generator_eq]
  apply UpperAffine.ext <;> simp [step, scale, shift, period, element, d.base_row, d.slope_row,
    d.offset_row, add_comm]
  field_simp [d.pos.ne']

theorem step_center :
    d.step * d.lattice.center.val = (d.lattice.center ^ d.N.det).val * d.step := by
  rw [d.center_eq, d.center_pow_eq]
  apply UpperAffine.ext <;> simp [step, scale, shift, add_comm]

theorem conj_generator (i : Fin 2) :
    MulAut.conj d.step (d.lattice.generator i).val = (d.lattice.period (d.N i) (d.p i)).val := by
  rw [MulAut.conj_apply, d.step_generator, mul_inv_cancel_right]

theorem conj_center :
    MulAut.conj d.step d.lattice.center.val = (d.lattice.center ^ d.N.det).val := by
  rw [MulAut.conj_apply, d.step_center, mul_inv_cancel_right]

def transform (l : Fin 2 → ℤ) (k : ℤ) : d.lattice.group :=
  d.lattice.period (d.N 0) (d.p 0) ^ l 0 * d.lattice.period (d.N 1) (d.p 1) ^ l 1 *
    (d.lattice.center ^ d.N.det) ^ k

theorem conj_period (l : Fin 2 → ℤ) (k : ℤ) :
    MulAut.conj d.step (d.lattice.period l k).val = (d.transform l k).val := by
  rw [d.lattice.normal_form]
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow, map_mul, map_zpow, d.conj_generator,
    d.conj_center, transform]

theorem normalizes : d.step ∈ Subgroup.normalizer (d.lattice.group : Set UpperAffine) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨l, k, he⟩ := d.lattice.exists_period ⟨g, hg⟩
    have he' : (d.lattice.period l k).val = g := congrArg Subtype.val he
    change MulAut.conj d.step g ∈ d.lattice.group
    rw [← he', d.conj_period]
    exact (d.transform l k).property
  apply d.lattice.le_of_unimodular _ d.N d.unimodular d.p
  · refine ⟨(d.lattice.center ^ d.N.det).val, Subtype.property _, ?_⟩
    change MulAut.conj d.step _ = _
    rw [Subgroup.coe_zpow, map_zpow, d.conj_center, Subgroup.coe_zpow, ← zpow_mul]
    rcases d.det with h|h <;> simp [h]
  intro i
  exact ⟨_, (d.lattice.generator i).property, d.conj_generator i⟩

end ComplexGeometry.InoueNMatrix
