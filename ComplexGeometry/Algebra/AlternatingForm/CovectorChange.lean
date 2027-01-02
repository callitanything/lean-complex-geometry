module

public import ComplexGeometry.Algebra.AlternatingForm.NormalCovector
import ComplexGeometry.Algebra.AlternatingForm.NormalChange
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order

/-!
# Transformation laws for normal coordinates
-/

public section

open Function LinearMap Module

namespace ComplexGeometry

variable {F E : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  (e : E ≃ₗ[ℂ] F × ℂ) {u : F →ₗ[ℂ] E} {v : E →ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] in
theorem surjective_smul_covector (hv : Surjective v) {c : ℂ} (hc : c ≠ 0) :
    Surjective (c • v) := by
  intro z
  obtain ⟨y,hy⟩ := hv (z / c)
  exact ⟨y,by rw [LinearMap.smul_apply,smul_eq_mul,hy,mul_div_cancel₀ _ hc]⟩

omit [FiniteDimensional ℂ E] in
theorem normalDeterminant_smul (hu : Injective u) (hv : Surjective v)
    (hvu : v.comp u = 0) {c : ℂ} (hc : c ≠ 0) :
    normalDeterminant e u (c • v) = normalDeterminant e u v / c := by
  obtain ⟨z,hz⟩ := hv 1
  have h : (c • v).comp u = 0 := by rw [LinearMap.smul_comp,hvu,smul_zero]
  have he := (det_coprod_eq_normalDeterminant_apply e hu (surjective_smul_covector hv hc)
    h z).symm.trans (det_coprod_eq_normalDeterminant_apply e hu hv hvu z)
  rw [LinearMap.smul_apply,smul_eq_mul,hz,mul_one,mul_one] at he
  exact (eq_div_iff hc).mpr he

theorem normalCovector_change (hu : Injective u)
    (r : F ≃ₗ[ℂ] F) (g : E ≃ₗ[ℂ] E)
    (hu' : Injective (g.toLinearMap.comp (u.comp r.toLinearMap))) (z : E) :
    normalCovector e hu' z =
      LinearMap.det g.toLinearMap * normalCovector e hu (g.symm z) * LinearMap.det r.toLinearMap := by
  let v := normalCovector e hu
  have hv := normalCovector_surjective e hu
  have hvu := normalCovector_comp e hu
  have hv' : Surjective (v.comp g.symm.toLinearMap) := hv.comp g.symm.surjective
  have hvu' : (v.comp g.symm.toLinearMap).comp (g.toLinearMap.comp (u.comp r.toLinearMap)) = 0 := by
    apply LinearMap.ext
    intro x
    simpa [v] using DFunLike.congr_fun hvu (r x)
  rw [normalCovector_apply,det_coprod_eq_normalDeterminant_apply e hu' hv' hvu',
    normalDeterminant_change_fiber e hu hv hvu,normalCovector_apply e hu,
    det_coprod_eq_normalDeterminant_apply e hu hv hvu]
  change _ * v (g.symm z) = _
  unfold v
  ring

end ComplexGeometry
