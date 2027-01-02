module

import ComplexGeometry.Sheaf.Period.Translation.TorsionSlice
import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticInvariants
public import ComplexGeometry.Manifold.Product.ComplexProductModel
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Manifold.Product.ComplexProductMap
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
import ComplexGeometry.Torus.Addition
import ComplexGeometry.Torus.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Sheaf.Finite.Cover.SelfCoverPullback

/-!
# Restriction to a slice in the presence of a coupled rotation and torsion shift
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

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
theorem holomorphicFirstPullback_slice_eq_zero_of_rotation
    (x : holomorphicCohomology E Y 1) (b : EllipticQuotient B) :
    holomorphicCohomologyPullback (contMDiff_product_incl b) 1
      (holomorphicCohomologyPullback hp 1 x) = 0 := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  let : CompactSpace (EllipticQuotient B) := compactSpace_complexTorus B
  have hw : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z ↦ q z + z) :=
    (contMDiff_torus_add L).comp (contMDiff_product_pair hq.contMDiff contMDiff_id)
  let v := holomorphicCohomologyPullback hp 1 x
  apply eq_zero_of_invariant_elliptic_sum hq hw
    (holomorphicCohomologyPullback (contMDiff_product_incl b) 1 v)
  have hs : holomorphicCohomologyPullback (contMDiff_product_incl (b + t)) 1 v =
      holomorphicCohomologyPullback (contMDiff_product_incl b) 1 v := by
    apply holomorphicFirstPullback_eq_of_nsmul B hn _ v
    simp only [smul_add, ht, add_zero]
  calc
    _ = holomorphicCohomologyPullback hw 1
        (holomorphicCohomologyPullback (contMDiff_product_incl (b + t)) 1 v) := by rw [hs]
    _ = holomorphicCohomologyPullback ((contMDiff_product_incl (b + t)).comp hw) 1 v :=
      (holomorphicCohomologyPullback_comp (contMDiff_product_incl (b + t)) hw v).symm
    _ = holomorphicCohomologyPullback (hp.comp ((contMDiff_product_incl (b + t)).comp hw)) 1 x :=
      (holomorphicCohomologyPullback_comp hp ((contMDiff_product_incl (b + t)).comp hw) x).symm
    _ = holomorphicCohomologyPullback (hp.comp (contMDiff_product_incl b)) 1 x := by
      simp only [Function.comp_def, he]
    _ = holomorphicCohomologyPullback (contMDiff_product_incl b) 1 v :=
      holomorphicCohomologyPullback_comp hp (contMDiff_product_incl b) x

end ComplexGeometry
