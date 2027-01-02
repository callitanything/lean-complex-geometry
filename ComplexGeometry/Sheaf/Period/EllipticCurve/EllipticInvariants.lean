module

import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticSumPullback
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Sheaf.Finite.Cover.CompactCoverTrace
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
import ComplexGeometry.Torus.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Fibration.Tube.Comparison.ProductDetection

/-!
# Invariant first cohomology under a rotation with isogenous difference
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  {q : EllipticQuotient L → EllipticQuotient L}
  (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q)

include hq in
theorem eq_zero_of_invariant_elliptic_sum
    (hw : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z ↦ q z + z))
    (x : holomorphicCohomology ℂ (EllipticQuotient L) 1)
    (hx : holomorphicCohomologyPullback hw 1 x = x) :
    x = 0 := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  have hsum := holomorphicFirstPullback_elliptic_sum L hq.contMDiff
    (contMDiff_id : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (id : EllipticQuotient L → EllipticQuotient L))
    hw (fun _ ↦ rfl) x
  rw [hx, holomorphicCohomologyPullback_id] at hsum
  have hz : holomorphicCohomologyPullback hq.contMDiff 1 x = 0 := by
    exact (add_eq_right.mp hsum.symm)
  apply injective_holomorphicFirstPullback_of_compact_localDiffeomorph hq
  simpa only [map_zero] using hz

end ComplexGeometry
