module

public import ComplexGeometry.Algebra.LinearMap.QuotientSnake
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of the kernel and cokernel left by a free presentation
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  {a : A →ₗ[k] A} {b : B →ₗ[k] B} {c : C →ₗ[k] C}
  {i : A →ₗ[k] B} {p : B →ₗ[k] C}
  (hi : i.comp a = b.comp i) (hp : p.comp b = c.comp p)

include hi hp in
/-- Injectivity of the middle endomorphism allows torsion in the quotient.
Only finiteness of the first two cokernels is required. -/
theorem finiteDimensional_quotient_index
    (he : Exact i p) (hi₀ : Injective i) (hp₀ : Surjective p) (hb : Injective b)
    [FiniteDimensional k (A ⧸ a.range)] [FiniteDimensional k (B ⧸ b.range)] :
    FiniteDimensional k c.ker ∧ FiniteDimensional k (C ⧸ c.range) ∧
      finrank k (C ⧸ c.range) + finrank k (A ⧸ a.range) =
        finrank k (B ⧸ b.range) + finrank k c.ker := by
  obtain ⟨δ,hδ,hk⟩ := exists_injective_quotient_boundary hi hp he hi₀ hp₀ hb
  have hg := surjective_quotientMapOfSquare hp hp₀
  let := FiniteDimensional.of_injective δ hδ
  let := FiniteDimensional.of_surjective (quotientMapOfSquare hp) hg
  refine ⟨inferInstance,inferInstance,?_⟩
  have hf := (quotientMapOfSquare hi).finrank_range_add_finrank_ker
  have hr := (quotientMapOfSquare hp).finrank_range_add_finrank_ker
  rw [hk.linearMap_ker_eq,LinearMap.finrank_range_of_inj hδ] at hf
  rw [(exact_quotientMapOfSquare hi hp he hp₀).linearMap_ker_eq,
    LinearMap.range_eq_top.mpr hg,finrank_top] at hr
  omega

end ComplexGeometry
