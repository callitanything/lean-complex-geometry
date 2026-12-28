module

public import ComplexGeometry.Surface.Inoue.TypeM.Basis
public import ComplexGeometry.Surface.Inoue.Group.CubicPeriods
public import ComplexGeometry.Surface.Inoue.Group.CubicBasis

/-!
# An example from the substitution with polynomial X³ − X − 1
-/

@[expose] public noncomputable section

open Matrix

namespace ComplexGeometry.InoueMData

def cubicMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 1, 0]

theorem det_cubicMatrix : cubicMatrix.det = 1 := by
  norm_num [cubicMatrix, det_fin_three]

theorem exists_cubic : ∃ d : InoueMData, d.a ^ 3 = d.a + 1 ∧ d.b ^ 3 = d.b + 1 ∧
    d.L = Submodule.span ℤ (Set.range ![((1 : ℝ), (1 : ℂ)), (d.a, d.b), (d.a ^ 2, d.b ^ 2)]) := by
  obtain ⟨a, b, ha, hb, hv, ha', hb'⟩ := exists_cubic_multipliers
  let v : Fin 3 → ℝ × ℂ := ![(1, 1), (a, b), (a ^ 2, b ^ 2)]
  have he (i : Fin 3) : linear a b (v i) = ∑ j, cubicMatrix i j • v j := by
    fin_cases i <;> apply Prod.ext <;>
      simp [linear, cubicMatrix, v, Fin.sum_univ_three, ← pow_succ', ha', hb', add_comm]
    all_goals ring
  exact ⟨ofPeriods cubicMatrix det_cubicMatrix a b ha hb hv v
    (linearIndependent_cubic_powers a hb) he, ha', hb', rfl⟩

end ComplexGeometry.InoueMData
