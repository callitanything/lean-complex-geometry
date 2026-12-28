module

public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Algebra.AlternatingForm.PlaneArea
public import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Change of surface coordinates for contraction
-/

@[expose] public noncomputable section

namespace ComplexGeometry

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

theorem surfaceArea_eq_planeArea (v w : E) :
    surfaceArea e v w = planeArea ((Module.Basis.finTwoProd ℂ).map e.symm) v w := by
  simp [surfaceArea_apply,planeArea,Module.Basis.coord_apply,Module.Basis.coe_finTwoProd_repr,
    mul_comm]

theorem surfaceArea_map (g : E →ₗ[ℂ] E) (v w : E) :
    surfaceArea e (g v) (g w) = g.det * surfaceArea e v w := by
  rw [surfaceArea_eq_planeArea,surfaceArea_eq_planeArea,planeArea_map]

theorem surfaceVector_change (g : E ≃ₗ[ℂ] E) (p : E →ₗ[ℂ] ℂ) :
    g (surfaceVector e p) =
      g.toLinearMap.det • surfaceVector e (p.comp g.symm.toLinearMap) := by
  apply (surfaceVector e).symm.injective
  rw [map_smul,LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := g.surjective z
  change surfaceArea e (g (surfaceVector e p)) (g w) = _
  refine (surfaceArea_map e g.toLinearMap (surfaceVector e p) w).trans ?_
  rw [surfaceArea_surfaceVector]
  simp

end ComplexGeometry
