module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Transport of the fundamental group along a homotopy equivalence
-/

@[expose] public noncomputable section

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The induced group isomorphism at any base point. -/
def fundamentalGroupEquivOfHomotopy (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let t := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let a := FundamentalGroupoid.mk x
  exact MulEquiv.ofBijective (t.functor.mapEnd a)
    (((CategoryTheory.End.homEquiv (X := a)).trans t.fullyFaithfulFunctor.homEquiv).trans
      (CategoryTheory.End.homEquiv (X := t.functor.obj a)).symm).bijective

end ComplexGeometry
