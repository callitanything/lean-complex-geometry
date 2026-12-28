module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# A block determinant for the normal direction

Changing lifts of normal vectors amounts to a shear. The off-diagonal
block has no effect on the determinant even if the lower block is singular.
-/

@[expose] public noncomputable section

open Function LinearMap

namespace ComplexGeometry

variable {F D : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

/-- A triangular block map with identity on the first summand. -/
def triangularBlock (a : D →ₗ[ℂ] F) (d : D →ₗ[ℂ] D) : F × D →ₗ[ℂ] F × D :=
  (LinearMap.inl ℂ F D).coprod (a.prod d)

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ D] in
@[simp]
theorem triangularBlock_apply (a : D →ₗ[ℂ] F) (d : D →ₗ[ℂ] D) (x : F × D) :
    triangularBlock a d x = (x.1 + a x.2, d x.2) := by
  simp [triangularBlock]

theorem det_shearBlock (a : D →ₗ[ℂ] F) :
    LinearMap.det (triangularBlock a LinearMap.id) = 1 := by
  let S := triangularBlock a LinearMap.id
  let T : F × D →ₗ[ℂ] F × D := LinearMap.prodMap ((2 : ℂ) • LinearMap.id) LinearMap.id
  have hS : LinearMap.det S ≠ 0 := by
    have he : (triangularBlock (-a) LinearMap.id).comp S = LinearMap.id := by
      apply LinearMap.ext
      intro ⟨x, y⟩
      apply Prod.ext <;> simp [S, triangularBlock_apply]
    have hd := congrArg LinearMap.det he
    simp only [LinearMap.det_comp, LinearMap.det_id] at hd
    intro hz
    rw [hz, mul_zero] at hd
    exact zero_ne_one hd
  have hT : LinearMap.det T ≠ 0 := by
    change LinearMap.det (LinearMap.prodMap ((2 : ℂ) • (LinearMap.id : F →ₗ[ℂ] F))
      (LinearMap.id : D →ₗ[ℂ] D)) ≠ 0
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    simp
  have he : T.comp S = S.comp (S.comp T) := by
    apply LinearMap.ext
    intro ⟨x, y⟩
    apply Prod.ext <;> simp [T, S, triangularBlock_apply, two_smul, add_assoc, add_left_comm, add_comm]
  have hd := congrArg LinearMap.det he
  simp only [LinearMap.det_comp] at hd
  have hs : LinearMap.det S = LinearMap.det S * LinearMap.det S := by
    apply mul_left_cancel₀ hT
    calc
      _ = LinearMap.det S * (LinearMap.det S * LinearMap.det T) := hd
      _ = _ := by ring
  apply mul_left_cancel₀ hS
  simpa using hs.symm

theorem det_triangularBlock (a : D →ₗ[ℂ] F) (d : D →ₗ[ℂ] D) :
    LinearMap.det (triangularBlock a d) = LinearMap.det d := by
  have he : triangularBlock a d = (LinearMap.prodMap LinearMap.id d).comp
      (triangularBlock a LinearMap.id) := by
    apply LinearMap.ext
    intro ⟨x, y⟩
    apply Prod.ext <;> simp [triangularBlock_apply]
  rw [he, LinearMap.det_comp, det_shearBlock, LinearMap.det_prodMap]
  simp

theorem det_block_of_inl (b : F × D →ₗ[ℂ] F × D) (d : D →ₗ[ℂ] D)
    (hb : ∀ x, b (x, 0) = (x, 0)) (hd : ∀ y, (b (0, y)).2 = d y) :
    LinearMap.det b = LinearMap.det d := by
  let a : D →ₗ[ℂ] F := (LinearMap.fst ℂ F D).comp (b.comp (LinearMap.inr ℂ F D))
  have he : b = triangularBlock a d := by
    apply LinearMap.ext
    intro ⟨x, y⟩
    have hxy : (x, y) = (x, 0) + (0, y) := by simp
    rw [hxy, map_add, hb, triangularBlock_apply]
    have hh := hd y
    simp only [a, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.fst_apply] at *
    apply Prod.ext <;> simp_all
  rw [he, det_triangularBlock]

end ComplexGeometry
