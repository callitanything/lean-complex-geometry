module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant

/-!
# Completing a surjection to a system of linear coordinates
-/

public section

open Function Module

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_bijective_prod_of_surjective (e : E ≃ₗ[ℂ] F × D)
    (L : E →L[ℂ] D) (hL : Surjective L) :
    ∃ u : E →L[ℂ] F, Bijective (u.prod L) := by
  let v : E →ₗ[ℂ] D := L.toLinearMap
  have hE : Module.finrank ℂ E = Module.finrank ℂ F + Module.finrank ℂ D := by
    simpa using e.finrank_eq
  have hker : Module.finrank ℂ F = Module.finrank ℂ v.ker := by
    have hh := v.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL, finrank_top] at hh
    omega
  let q : F ≃ₗ[ℂ] v.ker := LinearEquiv.ofFinrankEq _ _ hker
  let j : F →ₗ[ℂ] E := v.ker.subtype.comp q.toLinearMap
  have hj : Injective j := (Submodule.subtype_injective _).comp q.injective
  have hvj : v.comp j = 0 := by
    apply LinearMap.ext
    intro x
    exact (q x).property
  let P : (F × D) ≃ₗ[ℂ] E := LinearEquiv.ofBijective (j.coprod (normalLift v))
    (bijective_coprod_of_rightInverse hj hvj (comp_normalLift v hL) e)
  let u : E →ₗ[ℂ] F := (LinearMap.fst ℂ F D).comp P.symm.toLinearMap
  refine ⟨u.toContinuousLinearMap, ?_⟩
  have hvP (z : F × D) : v (P z) = z.2 := by
    simp only [P, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply, map_add]
    have h₁ := congrFun (congrArg DFunLike.coe hvj) z.1
    have h₂ := congrFun (congrArg DFunLike.coe (comp_normalLift v hL)) z.2
    simpa using congrArg₂ (· + ·) h₁ h₂
  have he : (fun z : E ↦ (u.toContinuousLinearMap.prod L) z) = P.symm := by
    funext z
    apply Prod.ext
    · rfl
    · have hh := hvP (P.symm z)
      simpa [v] using hh
  change Bijective (fun z : E ↦ (u.toContinuousLinearMap.prod L) z)
  rw [he]
  exact P.symm.bijective

end ComplexGeometry
