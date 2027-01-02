module

public import Mathlib.Algebra.Module.Defs
public import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceChartVector
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Surface.Fibration.VerticalField.PowerDifferential
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Regularizing the vertical field at a fiber of arbitrary multiplicity
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- After dividing the differential of `a * v^(n+1)` by the coefficient
`h * v^n`, the remaining expression is defined even on `v = 0`. -/
def dividedSurfaceVector (a v h : X → ℂ) (n : ℕ) (x y : X) : E :=
  (h y)⁻¹ • surfaceVector e ((((n : ℂ) + 1) * a y) • chartDifferential E ℂ v x y +
    v y • chartDifferential E ℂ a x y)

variable {x y : X} {a v h t : X → ℂ}

theorem contMDiffAt_dividedSurfaceVector
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x) (hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v x)
    (hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ h x) (hn : h x ≠ 0) (n : ℕ) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (dividedSurfaceVector e a v h n x) x := by
  unfold dividedSurfaceVector
  refine (hh.inv₀ hn).smul (contMDiffAt_surfaceVector e ?_)
  intro w
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  exact ((contMDiffAt_const.mul ha).mul (contMDiffAt_chartDifferential hv w)).add
    (hv.mul (contMDiffAt_chartDifferential ha w))

theorem dividedSurfaceVector_ne_zero_iff (ha : a x ≠ 0) (hv : v x = 0) (hh : h x ≠ 0) (n : ℕ) :
    dividedSurfaceVector e a v h n x x ≠ 0 ↔ Surjective (modelDifferential E ℂ v x) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [dividedSurfaceVector,hv,zero_smul,add_zero,chartDifferential_scalar_self,
    LinearMap.surjective_iff_ne_zero]
  simp [smul_eq_zero,ha,hh,hn]

theorem dividedSurfaceVector_eq (hy : y ∈ (chartAt E x).source)
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y) (hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v y)
    (n : ℕ) (ht : t =ᶠ[𝓝 y] fun z ↦ a z * v z ^ (n + 1)) (hn : v y ^ n ≠ 0) :
    dividedSurfaceVector e a v h n x y =
      (h y * v y ^ n)⁻¹ • surfaceVector e (chartDifferential E ℂ t x y) := by
  rw [chartDifferential_mul_pow_succ hy ha hv n ht,map_smul,mul_inv,smul_smul,
    mul_assoc,inv_mul_cancel₀ hn,mul_one]
  rfl

end ComplexGeometry
