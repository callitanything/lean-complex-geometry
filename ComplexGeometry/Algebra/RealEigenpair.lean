module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A pair of real eigenvectors and the shifted system
-/

public section

namespace ComplexGeometry

theorem real_eigenpair_and_offsets (N : Matrix (Fin 2) (Fin 2) ℝ)
    {a b e : ℝ} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (u v : Fin 2 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : ∀ i, ∑ j, N i j * u j = a * u i)
    (hb : ∀ i, ∑ j, N i j * v j = b * v i) :
    v 0 * u 1 - v 1 * u 0 ≠ 0 ∧
      ∀ w : Fin 2 → ℝ, ∃! c : Fin 2 → ℝ, ∀ i, e * c i = (∑ j, N i j * c j) + w i := by
  classical
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, v 0; u 1, v 1]
  let μ : Fin 2 → ℝ := ![a, b]
  have hμ : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]
  have hcol0 : P.col 0 = u := by
    ext i
    fin_cases i <;> simp [P, Matrix.col]
  have hcol1 : P.col 1 = v := by
    ext i
    fin_cases i <;> simp [P, Matrix.col]
  have heig : ∀ i, Module.End.HasEigenvector N.mulVecLin (μ i) (P.col i) := by
    intro i
    fin_cases i
    · apply Module.End.hasEigenvector_iff.mpr
      change P.col 0 ∈ Module.End.eigenspace N.mulVecLin (μ 0) ∧ P.col 0 ≠ 0
      rw [hcol0]
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hu⟩
      ext j
      simpa [μ, Matrix.mulVec, dotProduct] using ha j
    · apply Module.End.hasEigenvector_iff.mpr
      change P.col 1 ∈ Module.End.eigenspace N.mulVecLin (μ 1) ∧ P.col 1 ≠ 0
      rw [hcol1]
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
      ext j
      simpa [μ, Matrix.mulVec, dotProduct] using hb j
  have hind := Module.End.eigenvectors_linearIndependent' N.mulVecLin μ hμ P.col heig
  have hP : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hind)).ne_zero
  have harea : v 0 * u 1 - v 1 * u 0 ≠ 0 := by
    have hh : P.det = u 0 * v 1 - v 0 * u 1 := by simp [P, Matrix.det_fin_two]
    intro he
    apply hP
    rw [hh]
    linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := e • 1 - N
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![e - a, e - b]
  have hMP : M * P = P * D := by
    have ha0 := ha 0
    have ha1 := ha 1
    have hb0 := hb 0
    have hb1 := hb 1
    simp only [Fin.sum_univ_two] at ha0 ha1 hb0 hb1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, P, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    all_goals nlinarith [ha0, ha1, hb0, hb1]
  have hM : M.det ≠ 0 := by
    have hh := congrArg Matrix.det hMP
    rw [Matrix.det_mul, Matrix.det_mul] at hh
    intro hz
    rw [hz, zero_mul] at hh
    have hD : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      simp [sub_ne_zero.mpr hea, sub_ne_zero.mpr heb]
    exact mul_ne_zero hP hD hh.symm
  refine ⟨harea, ?_⟩
  intro w
  let E := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 2)) M (isUnit_iff_ne_zero.mpr hM)
  have hE (x : Fin 2 → ℝ) : E x = M.mulVec x := by
    simp [E, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  refine ⟨E.symm w, ?_, ?_⟩
  · have hh := E.apply_symm_apply w
    rw [hE] at hh
    intro i
    have hi := congrFun hh i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;> linarith
  · intro x hx
    apply E.injective
    rw [E.apply_symm_apply, hE]
    ext i
    have hi := hx i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;> linarith

end ComplexGeometry
