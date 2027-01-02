module

import ComplexGeometry.Surface.Fibration.VerticalField.RepeatedFactor
public import ComplexGeometry.Surface.Fibration.VerticalField.DividedSurfaceVector
public import ComplexGeometry.Surface.Fibration.VerticalField.ReducedDifferential
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceChartVector
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import ComplexGeometry.Surface.Fibration.VerticalField.PowerDifferential

/-!
# Local cancellation in a vertical vector on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [DecidableEq J] (s : Finset J) (c : J → X → ℂ) (n : J → ℕ)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- Divide the vertical field by all repeated factors of its primitive
equation. The exponent `k` comes from the common fiber multiplicity. -/
def reducedSurfaceVector (a h : X → ℂ) (k : ℕ) (x y : X) : E :=
  (h y)⁻¹ • surfaceVector e ((((k : ℂ) + 1) * a y) • reducedProductDifferential s c n x y +
    (∏ i ∈ s, c i y) • chartDifferential E ℂ a x y)

variable {s c} {x y : X} {a h : X → ℂ}

theorem contMDiffAt_reducedSurfaceVector
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x)
    (hc : ∀ i ∈ s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) x)
    (hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ h x) (hn : h x ≠ 0) (k : ℕ) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (reducedSurfaceVector s c n e a h k x) x := by
  unfold reducedSurfaceVector
  refine (hh.inv₀ hn).smul (contMDiffAt_surfaceVector e ?_)
  intro w
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  exact ((contMDiffAt_const.mul ha).mul (contMDiffAt_reducedProductDifferential n hc w)).add
    ((ContMDiffAt.prod hc).mul (contMDiffAt_chartDifferential ha w))

theorem smul_reducedSurfaceVector
    (hy : y ∈ (chartAt E x).source)
    (hc : ∀ i ∈ s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) y) (k : ℕ) :
    (∏ i ∈ s, c i y ^ n i) • reducedSurfaceVector s c n e a h k x y =
      dividedSurfaceVector e a (fun z ↦ ∏ i ∈ s, c i z ^ (n i + 1)) h k x y := by
  rw [reducedSurfaceVector,dividedSurfaceVector,chartDifferential_reducedProduct n hy hc,
    prod_pow_succ_eq_mul_prod,smul_comm _ (h y)⁻¹,← map_smul,smul_add,
    smul_comm _ (((k : ℂ) + 1) * a y),smul_smul,smul_smul]

theorem reducedSurfaceVector_ne_zero {i : J} (hi : i ∈ s) (hz : c i x = 0)
    (ho : ∀ j ∈ s, j ≠ i → c j x ≠ 0) (hd : Surjective (modelDifferential E ℂ (c i) x))
    (ha : a x ≠ 0) (hh : h x ≠ 0) (k : ℕ) :
    reducedSurfaceVector s c n e a h k x x ≠ 0 := by
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hn : (n i : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n i))
  have hp : (∏ j ∈ s.erase i, c j x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ ho j
      (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [LinearMap.surjective_iff_ne_zero] at hd
  rw [reducedSurfaceVector,reducedProductDifferential_at_zero n hi hz,
    Finset.prod_eq_zero hi hz,zero_smul,add_zero,chartDifferential_scalar_self]
  simp [smul_eq_zero,ha,hh,hk,hn,hp,hd]

end ComplexGeometry
