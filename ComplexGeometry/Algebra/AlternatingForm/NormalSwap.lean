module

import ComplexGeometry.Algebra.AlternatingForm.NormalCovector
import Mathlib.LinearAlgebra.Basis.Fin
public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
import Mathlib.Analysis.Complex.Basic

/-!
# Exchanging the two tangent lines in complex dimension two
-/

public section

open Function

namespace ComplexGeometry

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {u w : ℂ →ₗ[ℂ] E} {p s : E →ₗ[ℂ] ℂ}

theorem det_coprod_swap (u w : ℂ →ₗ[ℂ] E) :
    LinearMap.det (e.toLinearMap.comp (u.coprod w)) =
      -LinearMap.det (e.toLinearMap.comp (w.coprod u)) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ),
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, LinearMap.comp_apply,
    LinearMap.coprod_apply, map_zero, zero_add, add_zero]
  ring

theorem det_coprod_tangent (hu : Injective u) (hp : Surjective p) (hpu : p.comp u = 0)
    (w : ℂ →ₗ[ℂ] E) :
    LinearMap.det (e.toLinearMap.comp (u.coprod w)) = normalDeterminant e u p * p (w 1) := by
  have he : w = LinearMap.toSpanSingleton ℂ E (w 1) := by
    apply LinearMap.ext
    intro z
    simp [← map_smul]
  exact (congrArg (fun y ↦ LinearMap.det (e.toLinearMap.comp (u.coprod y))) he).trans
    (det_coprod_eq_normalDeterminant_apply e hu hp hpu _)

/-- The two adjunction determinants use opposite orderings of the tangents. -/
theorem normalDeterminant_swap (hu : Injective u) (hp : Surjective p) (hpu : p.comp u = 0)
    (hw : Injective w) (hs : Surjective s) (hsw : s.comp w = 0) :
    normalDeterminant e u p * p (w 1) = -(normalDeterminant e w s * s (u 1)) := by
  rw [← det_coprod_tangent e hu hp hpu, ← det_coprod_tangent e hw hs hsw,
    det_coprod_swap e u w]

include e in
theorem transverse_swap (hu : Injective u) (hp : Surjective p) (hpu : p.comp u = 0)
    (hw : Injective w) (hs : Surjective s) (hsw : s.comp w = 0) (ht : p (w 1) ≠ 0) :
    s (u 1) ≠ 0 := by
  intro hz
  have he := normalDeterminant_swap e hu hp hpu hw hs hsw
  rw [hz, mul_zero, neg_zero] at he
  exact mul_ne_zero (normalDeterminant_ne_zero e hu hp hpu) ht he

theorem normalDeterminant_div_swap (hu : Injective u) (hp : Surjective p) (hpu : p.comp u = 0)
    (hw : Injective w) (hs : Surjective s) (hsw : s.comp w = 0) (ht : p (w 1) ≠ 0) :
    normalDeterminant e u p / s (u 1) = -normalDeterminant e w s / p (w 1) := by
  rw [div_eq_div_iff (transverse_swap e hu hp hpu hw hs hsw ht) ht, neg_mul]
  exact normalDeterminant_swap e hu hp hpu hw hs hsw

end ComplexGeometry
