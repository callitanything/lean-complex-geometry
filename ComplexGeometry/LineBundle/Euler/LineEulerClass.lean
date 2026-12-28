module

public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

/-!
# The Euler class of the real plane bundle of a line cocycle
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Module
open scoped ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

/-- The Euler class for the complex orientation of the underlying real plane bundle. -/
def eulerClass :
    (TopCat.of M).singularCohomology Singular.integerCoefficients.{0} ℤ
      Singular.integerCoefficients.{0} 2 :=
  complexEulerClass ℂ L.bundleCore.Fiber (r := 0) (finrank_self ℂ)

theorem eulerClass_eq_firstChernClass :
    L.eulerClass = firstChernClass ℂ L.bundleCore.Fiber := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]
  rfl

end ComplexGeometry.LineCocycle
