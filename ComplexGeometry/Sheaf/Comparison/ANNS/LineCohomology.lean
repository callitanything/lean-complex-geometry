module

import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
public import ComplexGeometry.Sheaf.Comparison.ANNS.Derived
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ANNS.ChapterII.RingedFree

/-!
# Cohomology of a line bundle in finite coordinates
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
open ANNS.ChapterII AnalyticGeometry.CartanSerre
variable {ι : Type*} (L : LineCocycle E M ι)

/-- Specialize the derived comparison to a line cocycle on its original cover. -/
def lineComparison (q : ℕ) :
    let _ := scalarModule (changeBase E M e L.moduleSheaf) (coordinateAtlas E M e).object.scalar q
    (Underlying.D _ q).obj (changeBase E M e L.moduleSheaf) ≃ₗ[ℂ] L.cohomology q :=
  derivedEquiv E M e L.moduleSheaf q

variable (h : Module.finrank ℂ E = 2)

/-- A choice of two complex coordinates on a surface model. -/
def model : E ≃L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (h.trans (Module.finrank_fin_fun ℂ).symm)

theorem surfaceRank :
    Ringed.Modules.Rank (X := (coordinateAtlas E M (model E h)).object.space.toRingedSpace)
      (changeBase E M (model E h) L.moduleSheaf) 1 :=
  rankOne E M (model E h) L

end ComplexGeometry.ANNSComparison
