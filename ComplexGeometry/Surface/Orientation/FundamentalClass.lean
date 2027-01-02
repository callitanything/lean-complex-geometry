module

public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# The fundamental class of a complex surface
-/

@[expose] public noncomputable section

namespace ComplexGeometry
open Module TauCeti Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E : Type} (X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- The fundamental class of a compact complex surface for the complex orientation. If the surface is
connected, the period of a closed four-form on this class is its integral, by
`deRhamPeriod_surfaceFundamentalClass`. The change of sign in `curveFundamentalClass` has no
counterpart here. -/
def surfaceFundamentalClass (hE : finrank ℂ E = 2) : IntegralHomology X 4 :=
  (complexFundamentalOrientation X (r := 1) hE).fundamentalClass
    (real_dimension_of_complex (r := 1) hE)

end ComplexGeometry
