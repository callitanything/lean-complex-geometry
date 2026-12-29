module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.DualBound
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.LocalRank
public import ComplexGeometry.Sheaf.Module.Scalar.Basic
public import ANNS.ChapterII.InternalHomFunctor

/-!
# A holomorphic bundle representing a locally free module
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

open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry.CartanSerre
open CategoryTheory.Limits
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {r : ℕ} (hf : HasFrames E M N r)
def framedBundle : HolBundle.Object (coordinateAtlas E M e) r :=
  HolBundle.Gluing.ofModule (rankTransport E M e N hf)

/-- A module with local frames agrees with the section sheaf of the recovered ANNS bundle. -/
def framedBundleIso : changeBase E M e N ≅ (framedBundle E M e N hf).sheaf :=
  HolBundle.Gluing.sectionIso (rankTransport E M e N hf)

/-- Transfer bundle cohomology back to the original module in every degree. -/
def cohomologyViaFrames (q : ℕ) :
    let F : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf := (framedBundle E M e N hf).sheaf
    let _ := scalarModule F (coordinateAtlas E M e).object.scalar q
    (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj F ≃ₗ[ℂ] moduleCohomology N q :=
  throughIso E M e N _ (framedBundleIso E M e N hf).symm q

end ComplexGeometry.ANNSComparison
