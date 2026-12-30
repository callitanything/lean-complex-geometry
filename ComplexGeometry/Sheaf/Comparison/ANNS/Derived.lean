module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Cohomology
public import ANNS.ChapterIII.CartanSerreScalars

/-!
# Derived cohomology in the transferred atlas
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
open ANNS.ChapterII AnalyticGeometry.CartanSerre Oka.Grauert.Serre

/-- Compare ANNS derived cohomology with module cohomology in any degree. -/
def derivedEquiv (q : ℕ) :
    let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
    (Underlying.D _ q).obj (changeBase E M e N) ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
  let _ := complexModule (coordinateAtlas E M e).object.scalar (changeBase E M e N) q
  exact (linearComparison (changeBase E M e N) (coordinateAtlas E M e).object.scalar q).trans
    (cohomologyEquiv E M e N q)

def throughIso (F : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf)
    (i : F ≅ changeBase E M e N) (q : ℕ) :
    let _ := scalarModule F (coordinateAtlas E M e).object.scalar q
    (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj F ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := scalarModule F (coordinateAtlas E M e).object.scalar q
  let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
  let f := ((Underlying.D (coordinateAtlas E M e).scalarSheaf q).mapIso i).toLinearEquiv
  let u : (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj F ≃ₗ[ℂ]
      (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj (changeBase E M e N) :=
    { toFun := fun x ↦ f x
      map_add' := fun x y ↦ map_add f x y
      map_smul' := fun c x ↦ f.map_smul ((coordinateAtlas E M e).object.scalar c) x
      invFun := fun y ↦ f.symm y
      left_inv := fun x ↦ f.symm_apply_apply x
      right_inv := fun y ↦ f.apply_symm_apply y }
  exact u.trans (derivedEquiv E M e N q)

end ComplexGeometry.ANNSComparison
