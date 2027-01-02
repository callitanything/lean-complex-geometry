module

public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order

/-!
# Change of coordinates for the determinant of an exact sequence
-/

public section

open Function LinearMap

namespace ComplexGeometry

variable {F D E : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup E] [Module ℂ E]

variable (e : E ≃ₗ[ℂ] F × D) {u : F →ₗ[ℂ] E} {v : E →ₗ[ℂ] D}

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ D] in
theorem normalDeterminant_change_identification (e' : E ≃ₗ[ℂ] F × D)
    (u : F →ₗ[ℂ] E) (v : E →ₗ[ℂ] D) :
    normalDeterminant e' u v =
      LinearMap.det (e'.toLinearMap.comp e.symm.toLinearMap) * normalDeterminant e u v := by
  have he : e'.toLinearMap.comp (u.coprod (normalLift v)) =
      (e'.toLinearMap.comp e.symm.toLinearMap).comp
        (e.toLinearMap.comp (u.coprod (normalLift v))) := by
    apply LinearMap.ext
    intro z
    simp
  rw [normalDeterminant, he, LinearMap.det_comp]
  rfl

/-- A change of the fiber coordinates acts on the right, a change of
ambient coordinates on the left and a change of base coordinates inversely. -/
theorem normalDeterminant_change (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) (r : F ≃ₗ[ℂ] F) (g : E ≃ₗ[ℂ] E) (k : D ≃ₗ[ℂ] D) :
    normalDeterminant e (g.toLinearMap.comp (u.comp r.toLinearMap))
      (k.toLinearMap.comp (v.comp g.symm.toLinearMap)) =
      LinearMap.det g.toLinearMap * normalDeterminant e u v *
        (LinearMap.det r.toLinearMap * LinearMap.det k.symm.toLinearMap) := by
  let u' := g.toLinearMap.comp (u.comp r.toLinearMap)
  let v' := k.toLinearMap.comp (v.comp g.symm.toLinearMap)
  let w' := g.toLinearMap.comp ((normalLift v).comp k.symm.toLinearMap)
  have hu' : Injective u' := g.injective.comp (hu.comp r.injective)
  have hv' : Surjective v' := k.surjective.comp (hv.comp g.symm.surjective)
  have hvu' : v'.comp u' = 0 := by
    apply LinearMap.ext
    intro x
    have hh := congrFun (congrArg DFunLike.coe hvu) (r x)
    simpa [u', v'] using congrArg k hh
  have hw' : v'.comp w' = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have hh := congrFun (congrArg DFunLike.coe (comp_normalLift v hv)) (k.symm y)
    simpa [v', w'] using congrArg k hh
  have he : e.toLinearMap.comp (u'.coprod w') =
      (e.toLinearMap.comp (g.toLinearMap.comp e.symm.toLinearMap)).comp
        ((e.toLinearMap.comp (u.coprod (normalLift v))).comp
          (LinearMap.prodMap r.toLinearMap k.symm.toLinearMap)) := by
    apply LinearMap.ext
    intro ⟨x, y⟩
    simp [u', w', LinearMap.coprod_apply, map_add]
  rw [normalDeterminant_eq_of_rightInverse e hu' hv' hvu' hw', he,
    LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_prodMap]
  simp only [normalDeterminant, mul_assoc]

theorem normalDeterminant_change_fiber (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) (r : F ≃ₗ[ℂ] F) (g : E ≃ₗ[ℂ] E) :
    normalDeterminant e (g.toLinearMap.comp (u.comp r.toLinearMap))
      (v.comp g.symm.toLinearMap) =
      LinearMap.det g.toLinearMap * normalDeterminant e u v *
        LinearMap.det r.toLinearMap := by
  have h := normalDeterminant_change e hu hv hvu r g (LinearEquiv.refl ℂ D)
  simpa using h

end ComplexGeometry
