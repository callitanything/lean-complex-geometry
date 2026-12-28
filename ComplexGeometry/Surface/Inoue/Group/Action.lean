module

public import ComplexGeometry.Surface.Inoue.Group.Conjugation
public import ComplexGeometry.Surface.Bielliptic.Group.DiagonalLattice

/-!
# The action on horizontal periods has no nonzero periodic point
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.InoueNMatrix

variable (d : InoueNMatrix)

def action : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun x := x 0 • d.N 0 + x 1 • d.N 1
  map_zero' := by simp
  map_add' x y := by simp [add_smul]; abel

theorem transform_index (l : Fin 2 → ℤ) (k : ℤ) :
    d.lattice.index (d.transform l k) = d.action l := by
  change (d.lattice.displacement (d.transform l k)).toAdd = _
  have hp (m : Fin 2 → ℤ) (n : ℤ) :
      (d.lattice.displacement (d.lattice.period m n)).toAdd = m :=
    d.lattice.index_period _ _
  simp [transform, ShearLattice.centre, hp, action]

theorem base_action (l : Fin 2 → ℤ) :
    d.lattice.base (ShearLattice.cast (d.action l)) =
      d.a * d.lattice.base (ShearLattice.cast l) := by
  have h := d.eigen_u 0
  have g := d.eigen_u 1
  simp only [Fin.sum_univ_two] at h g
  simp [lattice, ShearLattice.base, ShearLattice.cast, action]
  linear_combination (l 0 : ℝ) * h + (l 1 : ℝ) * g

theorem slope_action (l : Fin 2 → ℤ) :
    d.lattice.slope (ShearLattice.cast (d.action l)) =
      d.N.det / d.a * d.lattice.slope (ShearLattice.cast l) := by
  have h := d.eigen_v 0
  have g := d.eigen_v 1
  simp only [Fin.sum_univ_two] at h g
  simp [lattice, ShearLattice.slope, ShearLattice.cast, action]
  linear_combination (l 0 : ℝ) * h + (l 1 : ℝ) * g

theorem action_free (n : ℕ) (hn : 0 < n) (l : Fin 2 → ℤ)
    (hx : d.action^[n] l = l) : l = 0 := by
  let x := ShearLattice.cast l
  have he (k : ℕ) :
      d.lattice.base (ShearLattice.cast (d.action^[k] l)) = d.a ^ k * d.lattice.base x ∧
      d.lattice.slope (ShearLattice.cast (d.action^[k] l)) =
        (d.N.det / d.a : ℝ) ^ k * d.lattice.slope x := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      simp only [iterate_succ_apply', d.base_action, d.slope_action, ih.1, ih.2, pow_succ', mul_assoc,
        and_self]
  have h := he n
  rw [hx] at h
  have hb : d.lattice.base x = 0 := by
    by_contra h'
    exact (one_lt_pow₀ d.expands hn.ne').ne' ((mul_eq_right₀ h').mp h.1.symm)
  have hs : d.lattice.slope x = 0 := by
    by_contra h'
    exact d.norm_contracts.ne (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, (mul_eq_right₀ h').mp h.2.symm⟩).norm_eq_one
  apply ShearLattice.injective_cast
  change x = _
  rw [← d.lattice.coords_apply x, hb, hs]
  funext i
  fin_cases i <;> simp [ShearLattice.coords, ShearLattice.cast]

end ComplexGeometry.InoueNMatrix
