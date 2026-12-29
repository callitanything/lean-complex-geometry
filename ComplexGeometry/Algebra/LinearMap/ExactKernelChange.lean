module

public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Transport a boundary map into the kernel of a map with a different source
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {k A B C D F : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup F] [Module k F]
  {i : A →ₗ[k] B} {δ : B →ₗ[k] C} {f : C →ₗ[k] D} {t : F →ₗ[k] D}

theorem exists_surjective_exact_to_ker (hi : Exact i δ) (hδ : Exact δ f)
    (e : F ≃ₗ[k] C) (he : f.comp e.toLinearMap = t) :
    ∃ p : B →ₗ[k] t.ker, Exact i p ∧ Surjective p := by
  let p : B →ₗ[k] t.ker := (e.symm.toLinearMap.comp δ).codRestrict t.ker (fun v ↦ by
    rw [LinearMap.mem_ker, ← he, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    exact (hδ _).mpr ⟨v,rfl⟩)
  refine ⟨p,fun v ↦ ?_,fun w ↦ ?_⟩
  · rw [← hi v, ← Subtype.coe_injective.eq_iff]
    change e.symm (δ v) = 0 ↔ δ v = 0
    exact e.symm.map_eq_zero_iff
  · have hw : f (e w.val) = 0 :=
      (LinearMap.congr_fun he w.val).trans w.property
    obtain ⟨v,hv⟩ := (hδ _).mp hw
    exact ⟨v,Subtype.ext (show e.symm (δ v) = w.val by rw [hv, e.symm_apply_apply])⟩

end ComplexGeometry
