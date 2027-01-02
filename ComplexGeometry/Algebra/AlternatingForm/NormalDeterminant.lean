module

import ComplexGeometry.Algebra.LinearMap.BlockDeterminant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Determinant of a short exact sequence in fixed model spaces

Fix an identification of the middle space with a product. Adjoin lifts
of the last summand to the first map. Independence from the lifts follows
from a block determinant identity valid even for singular auxiliary maps.
-/

@[expose] public noncomputable section

open Function LinearMap

namespace ComplexGeometry

variable {F D E : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup E] [Module ℂ E]

variable (e : E ≃ₗ[ℂ] F × D) (u : F →ₗ[ℂ] E) (v : E →ₗ[ℂ] D)

open Classical in
/-- Choose a linear right inverse when one exists. -/
def normalLift : D →ₗ[ℂ] E :=
  if h : Surjective v then (v.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)).choose else 0

omit [FiniteDimensional ℂ D] in
theorem comp_normalLift (hv : Surjective v) :
    v.comp (normalLift v) = LinearMap.id := by
  simp [normalLift, hv, (v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hv)).choose_spec]

/-- Determinant with the fiber directions first. -/
def normalDeterminant : ℂ :=
  LinearMap.det (e.toLinearMap.comp (u.coprod (normalLift v)))

variable {u v}

theorem bijective_coprod_of_rightInverse
    (hu : Injective u) (hvu : v.comp u = 0) {w : D →ₗ[ℂ] E}
    (hw : v.comp w = LinearMap.id) (e : E ≃ₗ[ℂ] F × D) :
    Bijective (u.coprod w) := by
  have hzero (x : F) : v (u x) = 0 := by
    have h := congrFun (congrArg DFunLike.coe hvu) x
    simpa using h
  have hright (y : D) : v (w y) = y := by
    have h := congrFun (congrArg DFunLike.coe hw) y
    simpa using h
  have hi : Injective (u.coprod w) := by
    intro ⟨x, y⟩ ⟨x', y'⟩ he
    have hy : y = y' := by
      have hh := congrArg v he
      simpa [LinearMap.coprod_apply, map_add, hzero, hright] using hh
    subst y'
    have hx : x = x' := by
      apply hu
      have hh := he
      simp only [LinearMap.coprod_apply] at hh
      exact add_right_cancel hh
    subst x'
    rfl
  have hs : Surjective (e.toLinearMap.comp (u.coprod w)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (e.injective.comp hi)
  refine ⟨hi, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := hs (e z)
  exact ⟨x, e.injective hx⟩

theorem normalDeterminant_ne_zero (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) : normalDeterminant e u v ≠ 0 := by
  have hb := bijective_coprod_of_rightInverse hu hvu (comp_normalLift v hv) e
  let q : (F × D) ≃ₗ[ℂ] (F × D) := LinearEquiv.ofBijective
    (e.toLinearMap.comp (u.coprod (normalLift v))) (e.bijective.comp hb)
  change LinearMap.det q.toLinearMap ≠ 0
  exact q.isUnit_det'.ne_zero

theorem det_coprod_eq_normalDeterminant_mul (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) (w : D →ₗ[ℂ] E) :
    LinearMap.det (e.toLinearMap.comp (u.coprod w)) =
      normalDeterminant e u v * LinearMap.det (v.comp w) := by
  have hb := bijective_coprod_of_rightInverse hu hvu (comp_normalLift v hv) e
  let q : (F × D) ≃ₗ[ℂ] (F × D) := LinearEquiv.ofBijective
    (e.toLinearMap.comp (u.coprod (normalLift v))) (e.bijective.comp hb)
  let B := q.symm.toLinearMap.comp (e.toLinearMap.comp (u.coprod w))
  have hq (z : F × D) : v (e.symm (q z)) = z.2 := by
    simp only [q, LinearEquiv.ofBijective_apply, LinearMap.comp_apply, LinearMap.coprod_apply]
    have h₁ := congrFun (congrArg DFunLike.coe hvu) z.1
    have h₂ := congrFun (congrArg DFunLike.coe (comp_normalLift v hv)) z.2
    simpa [map_add] using congrArg₂ (· + ·) h₁ h₂
  have hB₁ (x : F) : B (x, 0) = (x, 0) := by
    change q.symm (e (u x + w 0)) = (x, 0)
    simp only [map_zero, add_zero]
    apply q.injective
    rw [q.apply_symm_apply]
    simp [q, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply]
  have hB₂ (y : D) : (B (0, y)).2 = (v.comp w) y := by
    have h := hq (B (0, y))
    change v (e.symm (q (q.symm (e (u 0 + w y))))) = (B (0, y)).2 at h
    simpa using h.symm
  have he : e.toLinearMap.comp (u.coprod w) = q.toLinearMap.comp B := by
    apply LinearMap.ext
    intro z
    change e (u.coprod w z) = q (q.symm (e (u.coprod w z)))
    exact (q.apply_symm_apply _).symm
  rw [he, LinearMap.det_comp, det_block_of_inl B (v.comp w) hB₁ hB₂]
  rfl

theorem normalDeterminant_eq_of_rightInverse (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) {w : D →ₗ[ℂ] E} (hw : v.comp w = LinearMap.id) :
    normalDeterminant e u v = LinearMap.det (e.toLinearMap.comp (u.coprod w)) := by
  have h := det_coprod_eq_normalDeterminant_mul e hu hv hvu w
  rw [hw, LinearMap.det_id, mul_one] at h
  exact h.symm

end ComplexGeometry
