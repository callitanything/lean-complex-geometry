module

import ComplexGeometry.Sheaf.Period.Translation.RotatingFiber
public import ComplexGeometry.Manifold.Product.ComplexProductModel
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Fibration.Tube.Comparison.ProductDetection
import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticIrregularity
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.EllipticCurve.Nontrivial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Bounding irregularity by the horizontal elliptic curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] nontrivial_ellipticQuotient

attribute [local instance] productCharts isManifold_product

variable {L B : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology B] [IsZLattice ℝ B]
  {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [CompactSpace Y]
  {p : EllipticQuotient L × EllipticQuotient B → Y}
  (hp : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p)
  {n : ℕ} (hn : 0 < n) {t : EllipticQuotient B} (ht : n • t = 0)
  {q : EllipticQuotient L → EllipticQuotient L}
  (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q)
  (he : ∀ a b, p (q a + a, b + t) = p (a, b))

include hn ht hq he in
theorem finrank_holomorphicFirst_le_one_of_rotation
    (hi : Injective (holomorphicCohomologyPullback hp 1)) :
    Module.finrank ℂ (holomorphicCohomology E Y 1) ≤ 1 := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  let : CompactSpace (EllipticQuotient B) := compactSpace_complexTorus B
  let T := (holomorphicCohomologyPullback (contMDiff_product_section (0 : EllipticQuotient L)) 1).comp
    (holomorphicCohomologyPullback hp 1)
  have hT : Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hzero : holomorphicCohomologyPullback hp 1 x = 0 := by
      apply eq_zero_of_holomorphicFirstPullback_slices (0 : EllipticQuotient L)
      · intro b
        exact holomorphicFirstPullback_slice_eq_zero_of_rotation hp hn ht hq he x b
      · exact hx
    apply hi
    simpa only [map_zero] using hzero
  have hdim := finrank_holomorphicCohomology_one_ellipticQuotient B
  let : Module.Finite ℂ (holomorphicCohomology ℂ (EllipticQuotient B) 1) :=
    Module.finite_of_finrank_pos (by rw [hdim]; decide)
  have hle := LinearMap.finrank_le_finrank_of_injective hT
  simpa only [hdim] using hle

end ComplexGeometry
