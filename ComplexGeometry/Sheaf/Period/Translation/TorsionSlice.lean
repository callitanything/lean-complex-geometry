module

public import ComplexGeometry.Sheaf.Finite.Cover.SelfCoverPullback
public import ComplexGeometry.Manifold.Product.ComplexProductMap
public import ComplexGeometry.Torus.EllipticCurve.Multiplication

/-!
# Restriction to slices translated by a torsion point
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] productCharts isManifold_product

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
  {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [ConnectedSpace X] [CompactSpace X]

theorem holomorphicFirstPullback_eq_of_nsmul {n : ℕ} (hn : 0 < n)
    {a b : EllipticQuotient L} (he : n • a = n • b)
    (x : holomorphicCohomology (E × ℂ) (X × EllipticQuotient L) 1) :
    holomorphicCohomologyPullback (contMDiff_product_incl a) 1 x =
      holomorphicCohomologyPullback (contMDiff_product_incl b) 1 x := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  have hp := isLocalDiffeomorph_product_snd_map (E := E) (M := X) (isLocalDiffeomorph_elliptic_nsmul L hn)
  apply holomorphicFirstPullback_eq_of_selfCover hp (contMDiff_product_incl a)
    (contMDiff_product_incl b) _ x
  funext y
  exact Prod.ext rfl he

end ComplexGeometry
