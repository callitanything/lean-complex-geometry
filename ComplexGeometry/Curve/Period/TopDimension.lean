module

public import ComplexGeometry.Topology.Betti.BettiDuality
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The top rational group of a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti CategoryTheory

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

theorem finrank_top_rationalCohomology_curve :
    finrank ℚ (RationalCohomology B 2) = 1 := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ B
  let : PathConnectedSpace B := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  rw [(TopCat.of B).finrank_singularCohomology (k := ℚ) 2]
  exact (finrank_rationalHomology_dual (complexHomologicalOrientation B)
    Complex.finrank_real_complex (p := 2) (q := 0) rfl).trans
    (finrank_singularHomology₀_eq_one (k := ℚ) (TopCat.of B))

theorem nonempty_rationalCohomology_two_curve :
    Nonempty (RationalCohomology B 2 ≃ₗ[ℚ] ℚ) :=
  (Module.nonempty_linearEquiv_of_finrank_eq_one
    (finrank_top_rationalCohomology_curve B)).map LinearEquiv.symm

end ComplexGeometry
