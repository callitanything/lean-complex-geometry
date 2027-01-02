module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Product charts for the boundaryless complex model

The standard product charts of Mathlib use a model type synonym.
Use them locally for a product model of the form `F × D`.
-/

public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (F D X B : Type*)
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace B] [ChartedSpace D B]

/-- Use the product atlas with the ordinary product of the model spaces. -/
@[expose, instance_reducible]
def productCharts : ChartedSpace (F × D) (X × B) :=
  prodChartedSpace F X D B

attribute [local instance] productCharts

variable {F D X B}

/-- The product of two complex manifolds is a complex manifold for the ordinary product model. -/
theorem isManifold_product [IsManifold 𝓘(ℂ, F) ∞ X] [IsManifold 𝓘(ℂ, D) ∞ B] :
    IsManifold 𝓘(ℂ, F × D) ∞ (X × B) := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold ((𝓘(ℂ, F)).prod 𝓘(ℂ, D)) ∞ (X × B))

theorem contMDiff_product_fst :
    ContMDiff 𝓘(ℂ, F × D) 𝓘(ℂ, F) ∞ (Prod.fst : X × B → X) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst (I := 𝓘(ℂ, F)) (J := 𝓘(ℂ, D))

theorem contMDiff_product_snd :
    ContMDiff 𝓘(ℂ, F × D) 𝓘(ℂ, D) ∞ (Prod.snd : X × B → B) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd (I := 𝓘(ℂ, F)) (J := 𝓘(ℂ, D))

theorem contMDiff_product_incl (b : B) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F × D) ∞ (fun x : X ↦ (x, b)) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

theorem surjective_mfderiv_product_snd (x : X × B) :
    Surjective (mfderiv 𝓘(ℂ, F × D) 𝓘(ℂ, D) (Prod.snd : X × B → B) x) := by
  rw [modelWithCornersSelf_prod, mfderiv_snd]
  intro y
  exact ⟨(0, y), rfl⟩

end ComplexGeometry
