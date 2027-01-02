module

import ComplexGeometry.Fibration.Tube.Comparison.ProductDetection
import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstConstant
import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticTranslation
public import ComplexGeometry.Torus.Addition
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.EllipticCurve.Nontrivial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The primitive class identity on an elliptic curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] nontrivial_ellipticQuotient

attribute [local instance] productCharts isManifold_product

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

theorem holomorphicFirstPullback_elliptic_addition
    (x : holomorphicCohomology ℂ (EllipticQuotient L) 1) :
    holomorphicCohomologyPullback (contMDiff_torus_add L) 1 x =
      holomorphicCohomologyPullback (contMDiff_product_fst (B := EllipticQuotient L) (D := ℂ)) 1 x +
      holomorphicCohomologyPullback (contMDiff_product_snd (X := EllipticQuotient L) (F := ℂ)) 1 x := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  apply sub_eq_zero.mp
  apply eq_zero_of_holomorphicFirstPullback_slices (a := (0 : EllipticQuotient L))
  · intro b
    rw [map_sub, map_add, ← holomorphicCohomologyPullback_comp,
      ← holomorphicCohomologyPullback_comp, ← holomorphicCohomologyPullback_comp]
    have h₁ : holomorphicCohomologyPullback ((contMDiff_torus_add L).comp
        (contMDiff_product_incl b)) 1 x = x := by
      simpa only [Function.comp_def] using holomorphicFirstPullback_elliptic_add L b x
    have h₂ : holomorphicCohomologyPullback ((contMDiff_product_fst
        (B := EllipticQuotient L) (D := ℂ)).comp (contMDiff_product_incl b)) 1 x = x := by
      simpa only [Function.comp_def] using holomorphicCohomologyPullback_id x
    have h₃ : holomorphicCohomologyPullback ((contMDiff_product_snd
        (X := EllipticQuotient L) (F := ℂ)).comp (contMDiff_product_incl b)) 1 x = 0 := by
      simpa only [Function.comp_def] using holomorphicFirstPullback_const b x
    rw [h₁, h₂, h₃, add_zero, sub_self]
  · rw [map_sub, map_add, ← holomorphicCohomologyPullback_comp,
      ← holomorphicCohomologyPullback_comp, ← holomorphicCohomologyPullback_comp]
    have h₁ : holomorphicCohomologyPullback ((contMDiff_torus_add L).comp
        (contMDiff_product_section (0 : EllipticQuotient L))) 1 x = x := by
      simpa only [Function.comp_def, zero_add] using holomorphicCohomologyPullback_id x
    have h₂ : holomorphicCohomologyPullback ((contMDiff_product_fst
        (B := EllipticQuotient L) (D := ℂ)).comp
        (contMDiff_product_section (0 : EllipticQuotient L))) 1 x = 0 := by
      simpa only [Function.comp_def] using holomorphicFirstPullback_const (0 : EllipticQuotient L) x
    have h₃ : holomorphicCohomologyPullback ((contMDiff_product_snd
        (X := EllipticQuotient L) (F := ℂ)).comp
        (contMDiff_product_section (0 : EllipticQuotient L))) 1 x = x := by
      simpa only [Function.comp_def] using holomorphicCohomologyPullback_id x
    rw [h₁, h₂, h₃, zero_add, sub_self]

end ComplexGeometry
