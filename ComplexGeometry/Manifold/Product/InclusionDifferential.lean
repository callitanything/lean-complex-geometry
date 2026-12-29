module

public import ComplexGeometry.Manifold.Product.ComplexProductModel

/-!
# The differential of a product slice is injective
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] productCharts

variable {E F X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace F B]

theorem injective_mfderiv_product_incl (b : B) (x : X) :
    Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E × F) (fun y : X ↦ (y,b)) x) := by
  have h : LeftInverse
      (mfderiv 𝓘(ℂ,E × F) 𝓘(ℂ,E) (Prod.fst : X × B → X) (x,b))
      (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E × F) (fun y : X ↦ (y,b)) x) := by
    intro v
    have he := mfderiv_comp x
      ((contMDiff_product_fst (F := E) (D := F) (X := X) (B := B)).mdifferentiableAt (by simp))
      ((contMDiff_product_incl (F := E) (D := F) (X := X) b).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (id : X → X) x = _ at he
    rw [mfderiv_id] at he
    exact (DFunLike.congr_fun he v).symm
  exact h.injective

end ComplexGeometry
