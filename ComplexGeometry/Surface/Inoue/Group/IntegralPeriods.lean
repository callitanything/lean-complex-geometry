module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Integral periods in an eigenvector basis

A unimodular transformation on the index set preserves the lattice
spanned by the vectors in both directions. Rows index vectors being
transformed.
-/

public section

open Function Set Matrix

namespace ComplexGeometry

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]

omit [DecidableEq ι] in
theorem integral_matrix_span_le (M : Matrix ι ι ℤ) (u v : ι → V)
    (he : ∀ i, u i = ∑ j, M i j • v j) :
    Submodule.span ℤ (range u) ≤ Submodule.span ℤ (range v) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [he i]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, rfl⟩)

theorem integral_matrix_inverse (M : Matrix ι ι ℤ) (hm : IsUnit M.det) (u v : ι → V)
    (he : ∀ i, u i = ∑ j, M i j • v j) (i : ι) :
    v i = ∑ j, M⁻¹ i j • u j := by
  simp_rw [he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul M hm]
  simp [Matrix.one_apply]

theorem integral_matrix_stable (M : Matrix ι ι ℤ) (hm : IsUnit M.det) (v : ι → V)
    (T : V →+ V) (hi : Injective T)
    (he : ∀ i, T (v i) = ∑ j, M i j • v j) (z : V) :
    T z ∈ Submodule.span ℤ (range v) ↔ z ∈ Submodule.span ℤ (range v) := by
  let f := T.toIntLinearMap
  have hm' : Submodule.map f (Submodule.span ℤ (range v)) = Submodule.span ℤ (range v) := by
    rw [Submodule.map_span, ← range_comp]
    apply le_antisymm (integral_matrix_span_le M (T ∘ v) v he)
    exact integral_matrix_span_le _ _ _ (integral_matrix_inverse M hm (T ∘ v) v he)
  conv_lhs => rw [← hm']
  exact ⟨fun ⟨x, hx, hx'⟩ ↦ (hi hx') ▸ hx, fun h ↦ ⟨z, h, rfl⟩⟩

end ComplexGeometry
