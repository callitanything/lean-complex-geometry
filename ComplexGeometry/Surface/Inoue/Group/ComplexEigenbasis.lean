module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# One real eigenvector and a conjugate pair in dimension three
-/

@[expose] public noncomputable section

open Matrix Module Function
open scoped ComplexConjugate

namespace ComplexGeometry

/-- Coordinates of the three eigenvectors of an integral matrix.
The conjugate vector is supplied by the reality of the matrix. -/
structure InoueMatrix where
  M : Matrix (Fin 3) (Fin 3) ℤ
  det : M.det = 1
  a : ℝ
  b : ℂ
  u : Fin 3 → ℝ
  v : Fin 3 → ℂ
  expands : 1 < a
  nonreal : b.im ≠ 0
  real_ne : u ≠ 0
  complex_ne : v ≠ 0
  real_eigen : ∀ i, ∑ j, (M i j : ℝ) * u j = a * u i
  complex_eigen : ∀ i, ∑ j, (M i j : ℂ) * v j = b * v i

namespace InoueMatrix

variable (d : InoueMatrix)

def values : Fin 3 → ℂ := ![(d.a : ℂ), d.b, conj d.b]

def vectors : Fin 3 → Fin 3 → ℂ :=
  ![fun i ↦ d.u i, d.v, fun i ↦ conj (d.v i)]

def P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j ↦ d.vectors j i)

def mat : Matrix (Fin 3) (Fin 3) ℂ := (Int.castRingHom ℂ).mapMatrix d.M

theorem values_injective : Injective d.values := by
  have h := d.nonreal
  intro i j he
  have hi := congrArg Complex.im he
  fin_cases i <;> fin_cases j <;> simp [values] at hi ⊢ <;> exfalso <;> apply h <;> linarith

theorem vectors_ne (i : Fin 3) : d.vectors i ≠ 0 := by
  intro he
  fin_cases i
  · apply d.real_ne
    funext j
    simpa [vectors] using congrFun he j
  · exact d.complex_ne he
  apply d.complex_ne
  funext j
  simpa [vectors] using congrFun he j

theorem eigen (j : Fin 3) : End.HasEigenvector d.mat.mulVecLin (d.values j) (d.vectors j) := by
  refine ⟨End.mem_eigenspace_iff.mpr ?_, d.vectors_ne j⟩
  funext i
  simp only [mat, RingHom.mapMatrix_apply, mulVecLin_apply, mulVec, dotProduct, map_apply,
    Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul]
  fin_cases j
  · simpa [vectors, values] using congrArg Complex.ofReal (d.real_eigen i)
  · exact d.complex_eigen i
  simpa [vectors, values, map_sum] using congrArg (starRingEnd ℂ) (d.complex_eigen i)

theorem isUnit_P : IsUnit d.P :=
  Matrix.linearIndependent_col_iff_isUnit.mp
    (End.eigenvectors_linearIndependent' d.mat.mulVecLin d.values d.values_injective d.vectors d.eigen)

theorem intertwine : d.mat * d.P = d.P * Matrix.diagonal d.values := by
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (End.mem_eigenspace_iff.mp (d.eigen j).1) i

theorem volume : d.a * ‖d.b‖ ^ 2 = 1 := by
  have hd : d.mat.det = 1 := by
    rw [mat, ← RingHom.map_det, d.det, map_one]
  have he := congrArg Matrix.det d.intertwine
  rw [det_mul, det_mul, hd, one_mul] at he
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp d.isUnit_P).ne_zero
  have hv : (Matrix.diagonal d.values).det = 1 :=
    mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)
  rw [det_diagonal, Fin.prod_univ_three] at hv
  change (d.a : ℂ) * d.b * conj d.b = 1 at hv
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hv
  exact_mod_cast hv

theorem independent : LinearIndependent ℝ (fun i ↦ (d.u i, d.v i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h₁ : ∑ j, c j * d.u j = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have h₂ : ∑ j, (c j : ℂ) * d.v j = 0 := by
    simpa [Prod.snd_sum, Complex.real_smul] using congrArg Prod.snd hc
  have he : ∑ j, (c j : ℂ) • d.P.row j = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, P, of_apply, Pi.zero_apply]
    fin_cases j
    · simpa [vectors] using congrArg Complex.ofReal h₁
    · exact h₂
    simpa [vectors, map_sum] using congrArg (starRingEnd ℂ) h₂
  have hr : LinearIndependent ℂ d.P.row := Matrix.linearIndependent_row_iff_isUnit.mpr d.isUnit_P
  exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp hr _ he i)

end InoueMatrix

end ComplexGeometry
