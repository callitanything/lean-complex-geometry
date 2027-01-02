module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order

/-!
# The determinant covector of a hyperplane

The determinant with the tangent vectors first induces a linear
isomorphism from the normal quotient to a copy of the ground field.
-/

@[expose] public noncomputable section

open Function LinearMap Module

namespace ComplexGeometry

variable {F E : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  (e : E ≃ₗ[ℂ] F × ℂ) {u : F →ₗ[ℂ] E} {v : E →ₗ[ℂ] ℂ}

include e in
theorem exists_normal_quotient (hu : Injective u) :
    ∃ v : E →ₗ[ℂ] ℂ, Surjective v ∧ v.ker = u.range := by
  have hd := u.range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hu,e.finrank_eq,finrank_prod,add_comm (finrank ℂ F)] at hd
  let a := LinearEquiv.ofFinrankEq (E ⧸ u.range) ℂ (Nat.add_right_cancel hd)
  refine ⟨a.toLinearMap.comp u.range.mkQ,a.surjective.comp u.range.mkQ_surjective,?_⟩
  ext x
  simp

omit [FiniteDimensional ℂ E] in
theorem det_coprod_eq_normalDeterminant_apply (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) (z : E) :
    LinearMap.det (e.toLinearMap.comp (u.coprod (LinearMap.toSpanSingleton ℂ E z))) =
      normalDeterminant e u v * v z := by
  have he : v.comp (LinearMap.toSpanSingleton ℂ E z) = LinearMap.mulRight ℂ (v z) := by
    apply LinearMap.ext
    intro t
    simp
  rw [det_coprod_eq_normalDeterminant_mul e hu hv hvu,he,LinearMap.det_mulRight]

theorem exists_normalCovector (hu : Injective u) :
    ∃ w : E →ₗ[ℂ] ℂ, Surjective w ∧ w.ker = u.range ∧ ∀ z,
      w z = LinearMap.det (e.toLinearMap.comp (u.coprod (LinearMap.toSpanSingleton ℂ E z))) := by
  obtain ⟨v,hv,hk⟩ := exists_normal_quotient e hu
  have hz : v.comp u = 0 := by
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (hk.symm ▸ (LinearMap.mem_range_self u x) : u x ∈ v.ker)
  have hd := normalDeterminant_ne_zero e hu hv hz
  refine ⟨normalDeterminant e u v • v,?_,(LinearMap.ker_smul v _ hd).trans hk,
    fun z ↦ (det_coprod_eq_normalDeterminant_apply e hu hv hz z).symm⟩
  intro z
  obtain ⟨x,hx⟩ := hv (z / normalDeterminant e u v)
  exact ⟨x,by rw [LinearMap.smul_apply,smul_eq_mul,hx,mul_div_cancel₀ _ hd]⟩

/-- The normal component of a vector in the determinant coordinates. -/
def normalCovector (hu : Injective u) : E →ₗ[ℂ] ℂ := (exists_normalCovector e hu).choose

theorem normalCovector_surjective (hu : Injective u) : Surjective (normalCovector e hu) :=
  (exists_normalCovector e hu).choose_spec.1

theorem ker_normalCovector (hu : Injective u) : (normalCovector e hu).ker = u.range :=
  (exists_normalCovector e hu).choose_spec.2.1

theorem normalCovector_apply (hu : Injective u) (z : E) :
    normalCovector e hu z =
      LinearMap.det (e.toLinearMap.comp (u.coprod (LinearMap.toSpanSingleton ℂ E z))) :=
  (exists_normalCovector e hu).choose_spec.2.2 z

theorem normalCovector_comp (hu : Injective u) : (normalCovector e hu).comp u = 0 := by
  apply LinearMap.ext
  intro z
  change normalCovector e hu (u z) = 0
  rw [← LinearMap.mem_ker,ker_normalCovector]
  exact LinearMap.mem_range_self u z

end ComplexGeometry
