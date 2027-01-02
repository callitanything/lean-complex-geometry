module

import ComplexGeometry.Algebra.LinearMap.SquareIntertwining
public import ComplexGeometry.Torus.Affine
import ComplexGeometry.Torus.EllipticCurve.Multiplication
import ComplexGeometry.Sheaf.Finite.Cover.CompactCoverTrace
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticIrregularity
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Torus.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Translation invariance of first holomorphic cohomology on an elliptic curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

theorem holomorphicFirstPullback_elliptic_add (t : EllipticQuotient L)
    (x : holomorphicCohomology ℂ (EllipticQuotient L) 1) :
    holomorphicCohomologyPullback (isLocalDiffeomorph_torus_add L t).contMDiff 1 x = x := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  let hT := isLocalDiffeomorph_torus_add L t
  let hD := isLocalDiffeomorph_elliptic_nsmul L (n := 2) (by decide)
  let u := holomorphicCohomologyPullback hT.contMDiff 1
  let v := holomorphicCohomologyPullback hD.contMDiff 1
  apply apply_eq_self_of_square_intertwining (finrank_holomorphicCohomology_one_ellipticQuotient L)
    u v (injective_holomorphicFirstPullback_of_compact_localDiffeomorph hT)
    (injective_holomorphicFirstPullback_of_compact_localDiffeomorph hD) ?_ x
  intro y
  have he : (fun q : EllipticQuotient L ↦ 2 • q) ∘ (fun q ↦ q + t) =
      ((fun q : EllipticQuotient L ↦ q + t) ∘ (fun q ↦ q + t)) ∘ (fun q ↦ 2 • q) := by
    funext q
    simp only [Function.comp_apply, two_nsmul]
    abel
  change holomorphicCohomologyPullback hT.contMDiff 1
      (holomorphicCohomologyPullback hD.contMDiff 1 y) =
    holomorphicCohomologyPullback hD.contMDiff 1
      (holomorphicCohomologyPullback hT.contMDiff 1
        (holomorphicCohomologyPullback hT.contMDiff 1 y))
  calc
    _ = holomorphicCohomologyPullback (hD.contMDiff.comp hT.contMDiff) 1 y :=
      (holomorphicCohomologyPullback_comp hD.contMDiff hT.contMDiff y).symm
    _ = holomorphicCohomologyPullback ((hT.contMDiff.comp hT.contMDiff).comp hD.contMDiff) 1 y := by
      simp only [he]
    _ = holomorphicCohomologyPullback hD.contMDiff 1
        (holomorphicCohomologyPullback (hT.contMDiff.comp hT.contMDiff) 1 y) :=
      holomorphicCohomologyPullback_comp (hT.contMDiff.comp hT.contMDiff) hD.contMDiff y
    _ = _ := by rw [holomorphicCohomologyPullback_comp hT.contMDiff hT.contMDiff y]

end ComplexGeometry
