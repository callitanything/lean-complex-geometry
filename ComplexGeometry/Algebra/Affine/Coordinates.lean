module

import ComplexGeometry.Algebra.Affine.FixedPoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Coordinates for a free affine transformation in complex dimension two
-/

public section

open Module

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The two eigenvalues of the linear part are one and the determinant.
If these are distinct the corresponding coordinates diagonalize it. -/
theorem exists_affine_coordinates (hE : finrank ℂ E = 2) (A : E →ₗ[ℂ] E) (b : E)
    (hf : ∀ x : E, A x + b ≠ x) (hd : LinearMap.det A ≠ 1) :
    ∃ e : E ≃ₗ[ℂ] ℂ × ℂ, ∀ x, e (A x) = ((e x).1, LinearMap.det A * (e x).2) := by
  classical
  let e₀ := finBasisOfFinrankEq ℂ E hE
  let M : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix e₀ e₀ A
  let d : ℂ := LinearMap.det A
  have htrace : M 0 0 + M 1 1 - 1 - d = 0 := by
    have ht := trace_eq_one_add_det_of_no_fixed_point hE A b hf
    rw [LinearMap.trace_eq_matrix_trace ℂ e₀, Matrix.trace_fin_two] at ht
    change M 0 0 + M 1 1 = 1 + d at ht
    linear_combination ht
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 - d = 0 := by
    have hh := LinearMap.det_toMatrix e₀ A
    change Matrix.det M = d at hh
    rw [Matrix.det_fin_two] at hh
    linear_combination hh
  have hdet1 : LinearMap.det (A - (1 : ℂ) • (1 : Module.End ℂ E)) = 0 := by
    have hh := det_id_sub_eq_zero_of_no_fixed_point A b hf
    rw [← LinearMap.det_toMatrix e₀, map_sub, LinearMap.toMatrix_id, Matrix.det_fin_two] at hh
    simp only [Matrix.sub_apply, Matrix.one_apply, ite_true, ite_false, zero_ne_one,
      one_ne_zero] at hh
    rw [one_smul, ← LinearMap.det_toMatrix e₀, map_sub, LinearMap.toMatrix_one,
      Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, ite_true, ite_false, zero_ne_one,
      one_ne_zero]
    linear_combination hh
  have hdetd : LinearMap.det (A - d • (1 : Module.End ℂ E)) = 0 := by
    rw [← LinearMap.det_toMatrix e₀, map_sub, map_smul, LinearMap.toMatrix_one,
      Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, ite_false,
      zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
    change (M 0 0 - d) * (M 1 1 - d) - M 0 1 * M 1 0 = 0
    linear_combination hdet - d * htrace
  have heig1 : Module.End.eigenspace A 1 ≠ ⊥ := by
    rw [Module.End.eigenspace_def]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet1
  have heigd : Module.End.eigenspace A d ≠ ⊥ := by
    rw [Module.End.eigenspace_def]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdetd
  obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig1
  obtain ⟨v₂, hv₂, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heigd
  let μ : Fin 2 → ℂ := ![1, d]
  let v : Fin 2 → E := ![v₁, v₂]
  have hμ : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ, d]
  have hv : ∀ i, Module.End.HasEigenvector A (μ i) (v i) := by
    intro i
    fin_cases i
    · exact ⟨hv₁, hv₁0⟩
    · exact ⟨hv₂, hv₂0⟩
  have hlin : LinearIndependent ℂ v := Module.End.eigenvectors_linearIndependent' A μ hμ v hv
  let B : Basis (Fin 2) ℂ E := basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hE])
  have hB (i : Fin 2) : A (B i) = μ i • B i := by
    have h := (hv i).apply_eq_smul
    simpa [B] using h
  let e : E ≃ₗ[ℂ] ℂ × ℂ := B.equivFun.trans (LinearEquiv.finTwoArrow ℂ ℂ)
  let T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    (LinearMap.fst ℂ ℂ ℂ).prod (d • LinearMap.snd ℂ ℂ ℂ)
  have hcomm : e.toLinearMap.comp A = T.comp e.toLinearMap := by
    apply B.ext
    intro i
    simp only [LinearMap.comp_apply, hB, map_smul]
    fin_cases i <;> simp [e, T, μ, Module.Basis.equivFun_apply, Module.Basis.repr_self,
      LinearEquiv.finTwoArrow_apply]
  refine ⟨e, ?_⟩
  intro x
  have hx := DFunLike.congr_fun hcomm x
  simpa [T, d] using hx

end ComplexGeometry
