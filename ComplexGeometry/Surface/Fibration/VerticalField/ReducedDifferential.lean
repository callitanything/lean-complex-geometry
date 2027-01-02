module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Surface.Fibration.VerticalField.PowerDifferential

/-!
# A product differential with the repeated factors removed
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [DecidableEq J] (s : Finset J) (c : J → X → ℂ) (n : J → ℕ)

/-- The product rule for factors of multiplicity `n i + 1`, after
canceling the product with exponents `n i`. This formula uses no inverses. -/
def reducedProductDifferential (x y : X) : E →ₗ[ℂ] ℂ :=
  ∑ i ∈ s, (((n i : ℂ) + 1) * ∏ j ∈ s.erase i, c j y) • chartDifferential E ℂ (c i) x y

variable {s c} {x y : X}

theorem reducedProductDifferential_insert {i : J} (hi : i ∉ s) :
    reducedProductDifferential (E := E) (insert i s) c n x y =
      (((n i : ℂ) + 1) * ∏ j ∈ s, c j y) • chartDifferential E ℂ (c i) x y +
        c i y • reducedProductDifferential s c n x y := by
  unfold reducedProductDifferential
  rw [Finset.sum_insert hi,Finset.erase_insert hi,Finset.smul_sum]
  apply congrArg (fun v : E →ₗ[ℂ] ℂ ↦ (((n i : ℂ) + 1) * ∏ j ∈ s, c j y) •
    chartDifferential E ℂ (c i) x y + v)
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
  rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hi]),smul_smul]
  congr 1
  ring

theorem reducedProductDifferential_at_zero {i : J} (hi : i ∈ s) (hz : c i y = 0) :
    reducedProductDifferential (E := E) s c n x y =
      (((n i : ℂ) + 1) * ∏ j ∈ s.erase i, c j y) • chartDifferential E ℂ (c i) x y := by
  rw [← Finset.insert_erase hi, reducedProductDifferential_insert n (Finset.notMem_erase _ _),
    hz,zero_smul,add_zero,Finset.erase_insert (Finset.notMem_erase _ _)]

theorem contMDiffAt_reducedProductDifferential
    (h : ∀ i ∈ s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) x) (w : E) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun y ↦ reducedProductDifferential s c n x y w) x := by
  simp only [reducedProductDifferential,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply ContMDiffAt.sum
  intro i hi
  refine (contMDiffAt_const.mul ?_).mul (contMDiffAt_chartDifferential (h i hi) w)
  exact ContMDiffAt.prod fun j hj ↦ h j (Finset.mem_of_mem_erase hj)

end ComplexGeometry
