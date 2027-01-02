module

import ComplexGeometry.Topology.Cohomology.Rational.FourFaces
public import ComplexGeometry.Topology.Cohomology.Rational.Cup

/-!
# The fourfold product with its middle class repeated
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Singular HomologicalComplex

variable {X : Type} [TopologicalSpace X]

theorem rationalCup_four_edges (x y z w : RationalCohomology X 1) :
    rationalCup X 2 2 (rationalCup X 1 1 x y) (rationalCup X 1 1 z w) =
      rationalCup X 1 3 x (rationalCup X 2 1 (rationalCup X 1 1 y z) w) := by
  obtain ⟨a,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 1 x
  obtain ⟨b,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 1 y
  obtain ⟨c,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 1 z
  obtain ⟨d,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 1 w
  apply (rationalCochainEquiv X 4).injective
  simp only [rationalCup_homologyπ, ← ordinaryClass_rationalCocycle]
  exact congrArg _ (rationalCocycle_four_edges a b c d)

theorem rationalCup_repeated_middle (x y z : RationalCohomology X 1) :
    rationalCup X 2 2 (rationalCup X 1 1 x y) (rationalCup X 1 1 y z) = 0 := by
  rw [rationalCup_four_edges, isAlt_rationalCup_one X y, map_zero,
    LinearMap.zero_apply, map_zero]

end ComplexGeometry
