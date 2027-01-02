module

import ComplexGeometry.Algebra.LocalRing.ParameterQuotient
import ComplexGeometry.Algebra.LinearMap.QuotientIndex
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Finiteness.Cardinality
public import ComplexGeometry.Algebra.LocalRing.ParameterAction

/-!
# Specialization of a finitely generated module over a principal ideal domain
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]
  (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

variable {k M} [IsDomain R] [IsPrincipalIdealRing R] {I : Type*} [Fintype I]

/-- A presentation by a free module, with no condition on torsion in `M`.
The dimension of the special fiber is the rank of the module plus
the dimension of the kernel of multiplication by the parameter. -/
theorem finiteDimensional_parameterAction_of_surjective
    (ε : R →ₐ[k] k) {t : R} (hn : t ≠ 0) (ht : ∀ u, t ∣ u ↔ ε u = 0)
    (f : (I → R) →ₗ[R] M) (hf : Surjective f) :
    FiniteDimensional k (parameterAction k M t).ker ∧
    FiniteDimensional k (M ⧸ (parameterAction k M t).range) ∧
      finrank k (M ⧸ (parameterAction k M t).range) =
        finrank R M + finrank k (parameterAction k M t).ker := by
  let i := f.ker.subtype.restrictScalars k
  let p := f.restrictScalars k
  have he : Exact i p := LinearMap.exact_subtype_ker_map f
  have hi : i.comp (parameterAction k f.ker t) = (parameterAction k (I → R) t).comp i := rfl
  have hp : p.comp (parameterAction k (I → R) t) = (parameterAction k M t).comp p :=
    LinearMap.ext (fun v ↦ f.map_smul t v)
  have hb : Injective (parameterAction k (I → R) t) :=
    fun _ _ h ↦ funext fun j ↦ mul_left_cancel₀ hn (congrFun h j)
  obtain ⟨hK,hk⟩ := finiteDimensional_quotient_parameterAction f.ker ε ht
  obtain ⟨hP,hp'⟩ := finiteDimensional_quotient_parameterAction (I → R) ε ht
  obtain ⟨h₁,h₂,heq⟩ := finiteDimensional_quotient_index hi hp he
    f.ker.subtype_injective hf hb
  refine ⟨h₁,h₂,?_⟩
  have hr := f.ker.finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq] at hr
  rw [hk,hp'] at heq
  omega

theorem finiteDimensional_parameterAction [Module.Finite R M]
    (ε : R →ₐ[k] k) {t : R} (hn : t ≠ 0) (ht : ∀ u, t ∣ u ↔ ε u = 0) :
    FiniteDimensional k (parameterAction k M t).ker ∧
    FiniteDimensional k (M ⧸ (parameterAction k M t).range) ∧
      finrank k (M ⧸ (parameterAction k M t).range) =
        finrank R M + finrank k (parameterAction k M t).ker := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' (R := R) (M := M)
  exact finiteDimensional_parameterAction_of_surjective ε hn ht f hf

end ComplexGeometry
