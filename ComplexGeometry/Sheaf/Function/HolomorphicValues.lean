module

public import ComplexGeometry.AnalyticSet.Extremum.HolomorphicMinimum
public import ComplexGeometry.Sheaf.Function.ComplexValues
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# Evaluation of holomorphic functions on a complex manifold
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M)

/-- Holomorphic evaluation has the local minimum property, with no
global compactness assumption. -/
def holomorphicValues :
    ComplexValues (holomorphicAdditiveSheaf E M) where
  eval U := {
    toFun := fun s ↦ (show HolomorphicFunction E U from s).val
    map_zero' := by
      rfl
    map_add' := by
      intro s t
      rfl
  }
  restrict := by
    intro V W e s x
    rfl
  continuous := by
    intro V s
    exact (show HolomorphicFunction E V from s).contMDiff.continuous
  minimum := by
    intro V s
    exact constantAtImaginaryMin_of_contMDiff (E := E) (M := V)
      (show HolomorphicFunction E V from s).contMDiff

theorem holomorphicValues_extends {G : Type} [AddCommGroup G] (k : G →+ ℂ) :
    (holomorphicValues E M).Extends (constantToHolomorphic E M k) k := by
  intro V s x
  exact constantToHolomorphic_app E M k V s x

end ComplexGeometry
