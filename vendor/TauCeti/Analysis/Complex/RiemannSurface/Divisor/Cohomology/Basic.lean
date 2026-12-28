/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/RiemannSurface/Divisor/Cohomology/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.FiniteDimensional
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.FiniteDimensional
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.PointTwist
public import TauCeti.Topology.Sheaves.Cech.Skyscraper.Quotient

/-!
# The cohomology sequence of a point twist

For a divisor `D` on a compact Hausdorff complex curve and a point `x`, the point-twist
sequence gives the six-term exact sequence

`0 → O(D)(X) → O(D+x)(X) → ℂ → H¹(O(D)) → H¹(O(D+x)) → 0`.

This is the six-term sequence of a short exact sequence of sheaves ending in a skyscraper
(`CategoryTheory.ShortComplex.ShortExact.skyscraperConnecting`), applied to the point-twist
sequence, whose third term is the skyscraper with value `ℂ` at `x`.

Here cohomology is cover-colimit Čech cohomology with complex-vector-space coefficients.
The scalar map is the actual newly permitted coordinate coefficient, not an abstract quotient
map. The sequence ends because a skyscraper has no positive Čech cohomology, not because of
any assumption on the cohomological dimension of the curve. No finiteness of `H¹` is assumed
in the exactness statements. Consequently finiteness of the first cohomology is unchanged by
adding a point; when it is finite, adding a point raises `h⁰ - h¹` by one. These are the
point-twist steps in the Euler-characteristic calculation for divisor sheaves.

The cohomology of `O(0)` is that of the holomorphic structure sheaf
(`TauCeti.RiemannSurface.divisorCechCohomologyZeroIso`). Since every divisor is reached from `0`
by point twists, finiteness of `H¹(O(D))` does not depend on `D`
(`TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_one_iff`). On a compact Hausdorff
Riemann surface `H¹(X, 𝒪)` is finite-dimensional
(`TauCeti.RiemannSurface.finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules`),
so `H¹(O(D))` is finite-dimensional for every divisor
(`TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_one`).

On a compact connected curve the degree-zero cohomology of `𝒪(D)` has the dimension of its global
sections (`TauCeti.RiemannSurface.finrank_divisorCechCohomology_zero`).

Where `D + [x]` vanishes at `x`, the new coefficient of a global section is its value at `x`
(`TauCeti.RiemannSurface.pointTwistGlobalCoefficient_eq_apply`). For `𝒪(-[x]) → 𝒪` the constant
sections are a right inverse of the coefficient map
(`TauCeti.RiemannSurface.pointTwistGlobalCoefficient_pointTwistConstSection`). On a compact
connected curve `h⁰(𝒪) = 1`, so that coefficient map is bijective.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §16.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Cover-colimit Čech cohomology of the divisor sheaf, with its complex vector space
structure. In degree zero it identifies with the divisor's global sections. -/
abbrev divisorCechCohomology (D : WeilDivisor X) (n : ℕ) : ModuleCat.{0} ℂ :=
  (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj (divisorSheaf D).obj

variable (D : WeilDivisor X) (x : X)

/-- The map on Čech cohomology induced by the inclusion `O(D) → O(D+x)`. -/
def pointTwistCohomologyMap (n : ℕ) :
    divisorCechCohomology D n →ₗ[ℂ] divisorCechCohomology (D + WeilDivisor.ofPoint x) n :=
  ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map
    (divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x)).hom).hom

/-- The map on cohomology is induced by the native divisor inclusion. -/
theorem pointTwistCohomologyMap_def (n : ℕ) :
    pointTwistCohomologyMap D x n =
      ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map
        (divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x)).hom).hom := (rfl)

variable [IsManifold 𝓘(ℂ) 1 X]

variable (X) in
/-- The Čech cohomology of the divisor sheaf `𝒪(0)` is that of the structure sheaf, through the
identification `𝒪(0) ≅ 𝒪` of sheaves. -/
def divisorCechCohomologyZeroIso (n : ℕ) :
    divisorCechCohomology (0 : WeilDivisor X) n ≅
      (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) X).obj :=
  (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (divisorSheafZeroIso X))

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- `Hⁿ(X, 𝒪(0))` is finite-dimensional exactly when `Hⁿ(X, 𝒪)` is. -/
theorem finiteDimensional_divisorCechCohomology_zero_iff (n : ℕ) :
    FiniteDimensional ℂ (divisorCechCohomology (0 : WeilDivisor X) n) ↔
      FiniteDimensional ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) :=
  ⟨fun _ ↦ (divisorCechCohomologyZeroIso X n).toLinearEquiv.finiteDimensional,
    fun _ ↦ (divisorCechCohomologyZeroIso X n).toLinearEquiv.symm.finiteDimensional⟩

open Classical in
private theorem displayedPointTwist_shortExact :
    (ShortComplex.mk (divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x))
      (pointTwistMap D x) (divisorSheafMapOfLE_comp_pointTwistMap D x)).ShortExact :=
  ShortComplex.shortExact_of_iso (pointTwistSequenceIso D x) (pointTwistSequence_shortExact D x)

section Compact

variable [CompactSpace X] [ConnectedSpace X]

end Compact

variable [CompactSpace X] [T2Space X]

/-- The point-twist sequence ends at `H¹(O(D+x))`: the coefficient skyscraper has vanishing
positive Čech cohomology. -/
theorem pointTwistCohomologyMap_one_surjective :
    Function.Surjective (pointTwistCohomologyMap D x 1) := by
  classical
  exact (displayedPointTwist_shortExact D x).cechCohomology_map_one_surjective

/-- Finiteness of the first divisor cohomology is unchanged by adding a point. This does not
assert finiteness for any initial divisor. -/
theorem finiteDimensional_divisorCechCohomology_one_add_point_iff :
    FiniteDimensional ℂ (divisorCechCohomology (D + WeilDivisor.ofPoint x) 1) ↔
      FiniteDimensional ℂ (divisorCechCohomology D 1) := by
  classical
  exact (displayedPointTwist_shortExact D x).finiteDimensional_cechCohomology_one_iff

/-- **Finiteness of `H¹(X, 𝒪(D))` does not depend on `D`.** No finiteness is asserted for any
divisor. -/
theorem finiteDimensional_divisorCechCohomology_one_iff (D E : WeilDivisor X) :
    FiniteDimensional ℂ (divisorCechCohomology D 1) ↔
      FiniteDimensional ℂ (divisorCechCohomology E 1) := by
  suffices h : ∀ D : WeilDivisor X, FiniteDimensional ℂ (divisorCechCohomology D 1) ↔
      FiniteDimensional ℂ (divisorCechCohomology (0 : WeilDivisor X) 1) from (h D).trans (h E).symm
  exact WeilDivisor.induction_add_ofPoint Iff.rfl fun D x ↦ by
    rw [finiteDimensional_divisorCechCohomology_one_add_point_iff]

/-- On a compact Hausdorff Riemann surface, `H¹(X, 𝒪(D))` is finite-dimensional for every
divisor `D`, since `H¹(X, 𝒪)` is. -/
instance finiteDimensional_divisorCechCohomology_one (D : WeilDivisor X) :
    FiniteDimensional ℂ (divisorCechCohomology D 1) :=
  (finiteDimensional_divisorCechCohomology_one_iff D 0).mpr
    ((finiteDimensional_divisorCechCohomology_zero_iff 1).mpr inferInstance)

/-- The point-twist step of the Euler characteristic calculation: on a compact connected
Riemann surface, adding a point raises `h⁰ - h¹` by one. -/
theorem finrank_pointTwist_euler_characteristic [ConnectedSpace X] :
    (Module.finrank ℂ ((divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology (D + WeilDivisor.ofPoint x) 1) =
      (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) + 1 := by
  classical
  rw [(displayedPointTwist_shortExact D x).finrank_euler_characteristic,
    show Module.finrank ℂ (ModuleCat.of ℂ (ULift ℂ)) = 1 from
      finrank_ulift.trans (Module.finrank_self ℂ), Nat.cast_one]

end TauCeti.RiemannSurface
