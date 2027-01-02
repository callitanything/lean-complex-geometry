module

import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticAddition
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Manifold.Product.ComplexProductMap
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Fibration.Tube.Comparison.ProductDetection

/-!
# Additivity of the first holomorphic pullback for elliptic targets
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] productCharts isManifold_product

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
  {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {f g w : X → EllipticQuotient L}

theorem holomorphicFirstPullback_elliptic_sum
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g)
    (hw : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ w) (he : ∀ z, w z = f z + g z)
    (x : holomorphicCohomology ℂ (EllipticQuotient L) 1) :
    holomorphicCohomologyPullback hw 1 x =
      holomorphicCohomologyPullback hf 1 x + holomorphicCohomologyPullback hg 1 x := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  let q := contMDiff_product_pair hf hg
  have hh := congrArg (holomorphicCohomologyPullback q 1)
    (holomorphicFirstPullback_elliptic_addition L x)
  rw [map_add] at hh
  rw [← holomorphicCohomologyPullback_comp (contMDiff_torus_add L) q x,
    ← holomorphicCohomologyPullback_comp
      (contMDiff_product_fst (B := EllipticQuotient L) (D := ℂ)) q x,
    ← holomorphicCohomologyPullback_comp
      (contMDiff_product_snd (X := EllipticQuotient L) (F := ℂ)) q x] at hh
  simpa only [Function.comp_def, ← he] using hh

end ComplexGeometry
