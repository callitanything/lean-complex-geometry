module

public import Mathlib.Algebra.Module.Defs
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedgeRank

/-!
# Recover a covector and its associated vector from two minors
-/

@[expose] public noncomputable section

namespace ComplexGeometry

open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (k : Basis (Fin 2) ℂ E)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (p q r : E →ₗ[ℂ] ℂ)

theorem planeWedge_reconstruction :
    planeWedge k q r • p = planeWedge k p r • q - planeWedge k p q • r := by
  apply k.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp only [planeWedge,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul] <;> ring

theorem surfaceVector_reconstruction {a b c d u v : ℂ}
    (hn : planeWedge k q r ≠ 0) (h₁ : planeWedge k p r = b * u + a * v)
    (h₂ : planeWedge k p q = c * v) :
    d • surfaceVector e p =
      (d * (planeWedge k q r)⁻¹) •
        ((b * u + a * v) • surfaceVector e q - (c * v) • surfaceVector e r) := by
  rw [← h₁,← h₂,← map_smul (surfaceVector e) _ q,
    ← map_smul (surfaceVector e) _ r,← map_sub,← planeWedge_reconstruction,map_smul,
    smul_smul,inv_mul_cancel_right₀ hn]

theorem surfaceVector_independent {a b : ℂ}
    (hn : planeWedge k p q ≠ 0) (he : a • surfaceVector e p = b • surfaceVector e q) :
    a = 0 ∧ b = 0 := by
  rw [← map_smul,← map_smul] at he
  have h := (surfaceVector e).injective he
  have h₁ : a * planeWedge k p q = 0 := by
    have hz := congrArg (fun r ↦ planeWedge k r q) h
    simp only [planeWedge,LinearMap.smul_apply,smul_eq_mul] at hz ⊢
    linear_combination hz
  have h₂ : b * planeWedge k p q = 0 := by
    have hz := congrArg (fun r ↦ planeWedge k p r) h
    simp only [planeWedge,LinearMap.smul_apply,smul_eq_mul] at hz ⊢
    linear_combination -hz
  exact ⟨(mul_eq_zero.mp h₁).resolve_right hn,(mul_eq_zero.mp h₂).resolve_right hn⟩

end ComplexGeometry
