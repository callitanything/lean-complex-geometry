/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/Point.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Point

/-!
# Singular cohomology of a point

The singular cochains of a one-point space `X`, with coefficients `Hom(-, M)` applied to singular
chains with coefficients in `R`, are cochain homotopy equivalent to the module `Hom(R, M)` placed
in degree zero (`TauCeti.pointSingularCochainHomotopyEquiv`). This is the contravariant image of
the chain contraction `TauCeti.pointSingularChainHomotopyEquiv`, so it holds for arbitrary
coefficients: positive-degree singular cohomology of a point vanishes
(`TauCeti.isZero_singularCohomology_point`) without any projectivity, injectivity or
hereditary-ring hypothesis, as a universal coefficient argument would need. In degree zero the
comparison evaluates a cocycle on the unique singular vertex
(`TauCeti.singularCohomologyPointZeroIso`), and it sends the class of a constant cocycle, such as
the unit of the cup product, to its value.

Consequently a nullhomotopic map, which factors through a point up to homotopy, induces zero on
positive-degree singular cohomology (`TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic`),
and positive-degree singular cohomology of a contractible space vanishes
(`TauCeti.isZero_singularCohomology_of_contractibleSpace`). For the open sets of a categorical
cover in the sense of Lusternik and Schnirelmann, whose inclusions are nullhomotopic, this says
that every positive-degree class restricts to zero on each open of the cover, so comes from the
cohomology relative to that open (`TopPair.epi_singularCohomologyπ_of_nullhomotopic`), which is the
input to the cup-length lower bound for the Lusternik–Schnirelmann category.

## Main declarations

* `TauCeti.pointSingularCochainHomotopyEquiv`: the cochain homotopy equivalence between the
  singular cochains of a point and `Hom(R, M)` in degree zero, and
  `TauCeti.pointSingularCochainHomotopyEquiv_hom_f_zero_apply`, its formula in degree zero.
* `TauCeti.isZero_singularCohomology_point`: `Hⁿ(pt; M) = 0` for `n ≠ 0`.
* `TauCeti.singularCohomologyPointZeroIso`: `H⁰(pt; M) ≅ Hom(R, M)`, by evaluation on the unique
  vertex (`TauCeti.singularCohomologyPointZeroIso_hom_homologyπ_apply`), with inverse sending
  `e` to the class of the constant cocycle (`TauCeti.singularCohomologyPointZeroIso_inv_apply`).
  It is natural in both coefficients
  (`TauCeti.singularCohomologyPointZeroIso_hom_naturality_right` and
  `TauCeti.singularCohomologyPointZeroIso_hom_naturality_left`).
* `TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic` and
  `TauCeti.isZero_singularCohomology_of_contractibleSpace`.
* `TopPair.epi_singularCohomologyπ_of_nullhomotopic`: if the inclusion `A ⟶ X` is nullhomotopic,
  every positive-degree class of `X` comes from `Hⁿ(X, A)`.
* `TauCeti.isZero_singularCohomology_of_isEmpty`: the singular cohomology of the empty space
  vanishes.

The cochain contraction follows the unmerged Tau Ceti pull request
https://github.com/TauCetiProject/TauCeti/pull/20882.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.1 and 3.2.
* O. Cornea, G. Lupton, J. Oprea, D. Tanré, *Lusternik–Schnirelmann Category*, Mathematical
  Surveys and Monographs 103, AMS, 2003, Section 1.5, for the cup-length bound.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

section Point

variable (X : TopCat.{w}) [Unique X]

/-- **The singular cochains of a point contract onto `Hom(R, M)` in degree zero.** For a
one-point space `X`, the singular cochain complex `Hom(C(X; R), M)` is cochain homotopy
equivalent to the module `Hom(R, M)` placed in degree zero. The forward map evaluates a
zero-cochain on the unique singular vertex. -/
def pointSingularCochainHomotopyEquiv :
    HomotopyEquiv (X.singularCochainComplex R k M)
      ((CochainComplex.single₀ (ModuleCat.{v} k)).obj (ModuleCat.of k (R ⟶ M))) :=
  ((pointSingularChainHomotopyEquiv R X).linearYonedaFunctorMap k M).symm.trans
    (HomotopyEquiv.ofIso (ChainComplex.linearYonedaObjSingle₀Iso k R M))

/-- **The positive-degree singular cohomology of a point vanishes**, for arbitrary coefficients. -/
theorem isZero_singularCohomology_point {n : ℕ} (hn : n ≠ 0) :
    IsZero (X.singularCohomology R k M n) :=
  (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℕ) 0
    (ModuleCat.of k (R ⟶ M)) n hn).of_iso
      ((pointSingularCochainHomotopyEquiv R k M X).toHomologyIso n)

end Point

end TauCeti

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}

/-- **A nullhomotopic map induces zero on positive-degree singular cohomology**: up to homotopy
it factors through a point, whose positive-degree cohomology vanishes. -/
theorem singularCohomologyMap_eq_zero_of_nullhomotopic {X Y : TopCat.{w}} {f : X ⟶ Y}
    (hf : f.hom.Nullhomotopic) {n : ℕ} (hn : n ≠ 0) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n = 0 := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  let p : X ⟶ of PUnit.{w + 1} := ofHom (ContinuousMap.const X PUnit.unit)
  let s : of PUnit.{w + 1} ⟶ Y := ofHom (ContinuousMap.const _ y)
  -- The underlying continuous map of `p ≫ s` is `ContinuousMap.const X y` by definition, so `H`
  -- is a homotopy from `f` to `p ≫ s`.
  rw [Homotopy.congr_singularCohomologyMap (f := f) (g := p ≫ s) H R k M n,
    singularCohomologyMap_comp,
    (TauCeti.isZero_singularCohomology_point R k M (of PUnit.{w + 1}) hn).eq_of_tgt
      (TopCat.singularCohomologyMap s n) 0, zero_comp]

end TopCat

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}

end TopPair

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **The positive-degree singular cohomology of a contractible space vanishes**, for arbitrary
coefficients. -/
theorem isZero_singularCohomology_of_contractibleSpace (X : TopCat.{w}) [ContractibleSpace X]
    {n : ℕ} (hn : n ≠ 0) : IsZero (X.singularCohomology R k M n) := by
  rw [IsZero.iff_id_eq_zero, ← TopCat.singularCohomologyMap_id]
  exact TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic (f := 𝟙 X) (id_nullhomotopic X) hn

/-- **The singular cohomology of the empty space vanishes** in every degree, for arbitrary
coefficients: there are no singular simplices, so the singular cochain complex is zero. -/
theorem isZero_singularCohomology_of_isEmpty (X : TopCat.{w}) [IsEmpty X] (n : ℕ) :
    IsZero (X.singularCohomology R k M n) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    ((ChainComplex.linearYonedaFunctor k M).map_isZero
      ((TopCat.toSSet.obj X).isZero_chainComplex R).op)

end TauCeti
