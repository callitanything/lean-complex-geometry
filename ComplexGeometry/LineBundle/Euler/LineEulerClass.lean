module

public import ComplexGeometry.LineBundle.Bundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains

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

/-- The Euler class for the complex orientation of the underlying real plane bundle, with
the conventions of the TauCeti library. On a connected, locally compact Hausdorff manifold
with countable basis it is the negative of the first Chern class `firstChern`, by
`firstChernLift_eq_neg_eulerClass_of_connected`.
On a compact connected curve its value on `TauCeti.complexFundamentalClass` is the degree, by
`eulerNumber_eq_degree`. That class is the negative of `curveFundamentalClass`. -/
def eulerClass :
    (TopCat.of M).singularCohomology Singular.integerCoefficients.{0} ℤ
      Singular.integerCoefficients.{0} 2 :=
  complexEulerClass ℂ L.bundleCore.Fiber (r := 0) (finrank_self ℂ)

theorem eulerClass_eq_firstChernClass :
    L.eulerClass = firstChernClass ℂ L.bundleCore.Fiber := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]
  rfl

end ComplexGeometry.LineCocycle
