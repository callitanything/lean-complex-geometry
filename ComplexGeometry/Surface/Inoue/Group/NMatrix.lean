module

public import ComplexGeometry.Surface.Inoue.Group.RealEigenpair
public import ComplexGeometry.Algebra.Lattice.Shear.ShearGenerators

/-!
# Integral and spectral data of the two shear families of Inoue surfaces

The determinant selects the sign. The two real constants in the generators
are determined by the linear equations, including the quadratic correction.
-/

@[expose] public noncomputable section

namespace ComplexGeometry

structure InoueNMatrix where
  N : Matrix (Fin 2) (Fin 2) ℤ
  det : N.det = 1 ∨ N.det = -1
  a : ℝ
  u : Fin 2 → ℝ
  v : Fin 2 → ℝ
  expands : 1 < a
  u_ne : u ≠ 0
  v_ne : v ≠ 0
  eigen_u : ∀ i, ∑ j, (N i j : ℝ) * u j = a * u i
  eigen_v : ∀ i, ∑ j, (N i j : ℝ) * v j = N.det / a * v i
  p : Fin 2 → ℤ
  r : ℤ
  twist : r ≠ 0
  t : ℂ
  minus : N.det = -1 → t = 0

namespace InoueNMatrix

open ShearLattice

variable (d : InoueNMatrix)

theorem pos : 0 < d.a := one_pos.trans d.expands

theorem unimodular : IsUnit d.N.det := by
  rcases d.det with h|h <;> simp [h]

theorem abs_det : |(d.N.det : ℝ)| = 1 := by
  rcases d.det with h|h <;> simp [h]

theorem norm_contracts : ‖(d.N.det : ℝ) / d.a‖ < 1 := by
  rw [Real.norm_eq_abs, abs_div, d.abs_det, abs_of_pos d.pos, div_lt_one d.pos]
  exact d.expands

theorem spectral :
    d.v 0 * d.u 1 - d.v 1 * d.u 0 ≠ 0 ∧
    ∀ w : Fin 2 → ℝ, ∃! c : Fin 2 → ℝ, ∀ i,
      d.N.det * c i = (∑ j, (d.N i j : ℝ) * c j) + w i := by
  apply real_eigenpair_and_offsets ((Int.castRingHom ℝ).mapMatrix d.N)
    (a := d.a) (b := d.N.det / d.a) _ _ _ d.u d.v d.u_ne d.v_ne d.eigen_u d.eigen_v
  · exact ne_of_apply_ne norm (by rw [Real.norm_eq_abs, abs_of_pos d.pos]
                                  exact (d.norm_contracts.trans d.expands).ne')
  · exact ne_of_apply_ne abs (by rw [d.abs_det, abs_of_pos d.pos]; exact d.expands.ne)
  exact ne_of_apply_ne norm
    (by rw [Real.norm_eq_abs, d.abs_det]; exact d.norm_contracts.ne')

def D := (d.v 0 * d.u 1 - d.v 1 * d.u 0) / d.r

theorem D_ne : d.D ≠ 0 := div_ne_zero d.spectral.1 (by exact_mod_cast d.twist)

def rhs (i : Fin 2) : ℝ :=
  let x := ShearLattice.cast (d.N i)
  x 0 * (x 0 - 1) / 2 * d.u 0 * d.v 0 +
  x 1 * (x 1 - 1) / 2 * d.u 1 * d.v 1 + x 0 * x 1 * d.v 0 * d.u 1 + d.p i * d.D

def c : Fin 2 → ℝ := (d.spectral.2 d.rhs).choose

theorem offsets (i : Fin 2) :
    d.N.det * d.c i = (∑ j, (d.N i j : ℝ) * d.c j) + d.rhs i :=
  (d.spectral.2 d.rhs).choose_spec.1 i

theorem offsets_unique (c' : Fin 2 → ℝ) (h : ∀ i,
    d.N.det * c' i = (∑ j, (d.N i j : ℝ) * c' j) + d.rhs i) : c' = d.c :=
  (d.spectral.2 d.rhs).choose_spec.2 c' h

def lattice : ShearLattice where
  u := d.u
  v := d.v
  c := d.c
  r := d.r
  D := d.D
  twist := d.twist
  nz := d.D_ne
  area := by rw [D, mul_div_cancel₀ _ (show (d.r : ℝ) ≠ 0 by exact_mod_cast d.twist)]

end InoueNMatrix

end ComplexGeometry
