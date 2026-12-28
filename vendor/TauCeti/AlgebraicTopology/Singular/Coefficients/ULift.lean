/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Coefficients/ULift.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Singular homology with universe-lifted ring coefficients

For a ring `R : Type v` and a topological space `X : TopCat.{max v u}`, the singular homology of `X`
with coefficients in `R` can be formed in two ways:

* inside `ModuleCat.{max v u} R`, with coefficient object `ModuleCat.of R (ULift.{u} R)`, which is
  the form used by coefficient exact sequences and the Hurewicz homomorphism over `R`;
* inside `ModuleCat.{max v u} (ULift.{u} R)`, with coefficient ring `ULift.{u} R`, which is the
  homology of `TauCeti.singularChains (ULift.{u} R)` and compares directly with normalized cubical
  chains over `ULift.{u} R`.

Since restriction of scalars along `(ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R`
is exact and preserves all coproducts, the two agree: the `R`-module homology is the
`ULift.{u} R`-ring homology with its scalars restricted to `R` (`TopCat.singularHomologyUliftIso`).
On underlying abelian groups this furnishes a natural additive equivalence
`TopCat.singularHomologyUliftAddEquiv` intertwined with `ULift.up : R → ULift.{u} R`, and one
homology group vanishes if and only if the other does (`TopCat.isZero_singularHomology_ulift_iff`).

When `R = ℤ : Type 0`, `max 0 u` is definitionally `u`, so these declarations apply directly to
`X : TopCat.{u}` with coefficients in `ModuleCat.of ℤ (ULift.{u} ℤ)`.

In the lowest universe the `ℤ`-module `ULift ℤ`, the coefficients of fundamental classes, is
isomorphic to `ℤ` itself (`TauCeti.uliftIntIso`), so singular homology with either coefficients is
the same, naturally in the space (`TauCeti.uliftIntHomologyIso`).

## Main declarations

* `TopCat.singularHomologyUliftIso`: `Hₙ(X; ModuleCat.of R (ULift.{u} R))` is isomorphic to the
  restriction of scalars of `Hₙ(X; ModuleCat.of (ULift.{u} R) (ULift.{u} R))`.
* `TopCat.singularHomologyUliftAddEquiv`: the induced natural additive equivalence with the
  homology of `TauCeti.singularChains (ULift.{u} R)`.
* `TopCat.isZero_singularHomology_ulift_iff`: vanishing equivalence between the two models.
* `TauCeti.uliftIntHomologyIso`: singular homology with coefficients in `ULift ℤ` is singular
  homology with coefficients in `ℤ`.
* `TauCeti.uliftIntHomologyIso_hom_singularHomology₀Section`: reading coefficients `ULift ℤ` as
  `ℤ` sends the weighted class of a point to the weighted class of the point.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

namespace TopCat

end TopCat

namespace TauCeti

/-! ### Integer coefficients

Fundamental classes have coefficients in the `ℤ`-module `ULift ℤ`. Constructions with coefficients
in a ring `R` regarded as an `R`-module, such as homology twisted by a local system of
`R`-modules, take `R = ℤ` itself; the two coefficient modules give naturally isomorphic singular
homology. -/

/-- The integers and their lift to a universe, as isomorphic `ℤ`-modules. -/
def uliftIntIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  ULift.moduleEquiv.toModuleIso

/-- The isomorphism `ULift ℤ ≅ ℤ` forgets the lift. -/
@[simp]
theorem uliftIntIso_hom_apply (x : ULift.{0} ℤ) : uliftIntIso.hom.hom x = x.down :=
  (rfl)

/-- Singular homology with coefficients in `ULift ℤ` is singular homology with coefficients in
`ℤ`, naturally in the space. -/
def uliftIntHomologyIso (X : TopCat.{0}) (k : ℕ) :
    (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≅
      (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ ℤ) k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso uliftIntIso).app X

/-- The identification of singular homology with coefficients in `ULift ℤ` and in `ℤ` is the map
induced on homology by the coefficient isomorphism `uliftIntIso`. -/
theorem uliftIntHomologyIso_hom (X : TopCat.{0}) (k : ℕ) :
    (uliftIntHomologyIso X k).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uliftIntIso.hom).app X :=
  (rfl)

end TauCeti

end
