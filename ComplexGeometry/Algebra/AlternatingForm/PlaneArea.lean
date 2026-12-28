module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Complex.Basic

/-!
# A plane covector annihilating a fixed tangent vector
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (e : Basis (Fin 2) ℂ E)

/-- The area form of an ordered basis, evaluated on two vectors. -/
def planeArea (u v : E) : ℂ :=
  e.coord 0 u * e.coord 1 v - e.coord 0 v * e.coord 1 u

theorem planeArea_swap (u v : E) : planeArea e v u = -planeArea e u v := by
  unfold planeArea
  ring

theorem planeArea_smul (z : ℂ) (u v : E) : planeArea e (z • u) v = z * planeArea e u v := by
  simp only [planeArea,map_smul,smul_eq_mul]
  ring

theorem planeArea_eq_det (u v : E) : planeArea e u v = e.det ![u,v] := by
  simp [Basis.det_apply,Basis.toMatrix_apply,Matrix.det_fin_two,planeArea,Basis.coord_apply]

theorem planeArea_map (P : E →ₗ[ℂ] E) (u v : E) :
    planeArea e (P u) (P v) = LinearMap.det P * planeArea e u v := by
  rw [planeArea_eq_det,planeArea_eq_det,← e.det_comp]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem planeArea_exists_ne_zero {u : E} (hu : u ≠ 0) : ∃ v, planeArea e u v ≠ 0 := by
  by_contra! h
  apply hu
  have h₀ : e.repr u 0 = 0 := by simpa [planeArea,Basis.coord_apply] using h (e 1)
  have h₁ : e.repr u 1 = 0 := by simpa [planeArea,Basis.coord_apply] using h (e 0)
  apply e.repr.injective
  ext j
  fin_cases j <;> simp [h₀,h₁]

theorem planeArea_covector (p : E →ₗ[ℂ] ℂ) {u : E} (hu : u ≠ 0) (hp : p u = 0) :
    ∃ z : ℂ, ∀ v, z * planeArea e u v = p v := by
  obtain ⟨w,hw⟩ := planeArea_exists_ne_zero e hu
  refine ⟨p w / planeArea e u w,fun v ↦ ?_⟩
  field_simp
  have hex (v : E) : p v = e.coord 0 v * p (e 0) + e.coord 1 v * p (e 1) := by
    simpa only [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,Basis.coord_apply] using
      congrArg p (e.sum_repr v).symm
  rw [hex] at hp
  rw [hex w,hex v]
  unfold planeArea
  linear_combination (e.coord 0 w * e.coord 1 v - e.coord 0 v * e.coord 1 w) * hp

end ComplexGeometry
