/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Category/ModuleCat/Projective/Dimension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.FiniteLength

/-!
# Projective dimension bounds for modules

A common bound on the projective dimensions of simple modules also bounds every
module of finite length. This lets short resolutions of simple modules control higher
Ext groups of arbitrary finite-length modules, without choosing resolutions of their
successive extensions.

For a finitely generated module over a left Noetherian ring, vanishing of one Ext degree
against every finitely generated target detects the corresponding projective-dimension bound.
The proof adapts `ModuleCat.hasProjectiveDimensionLT_of_forall_finite` from
`Mathlib/RingTheory/Regular/ProjectiveDimension.lean` (Nailin Guan), removing commutativity.

Over a principal ideal ring without zero divisors, every module has projective dimension at most
one: a submodule of a projective module is free, and hence projective. This supplies the
hereditary condition in terms of Mathlib's projective-dimension predicate.

For a module of projective dimension at most one, the standard free presentation has
projective kernel and hence is a projective resolution of length one. More generally, for a
surjection `f` from a projective module onto `M`, the projective dimension of `M` is at most
`n + 1` exactly when that of `ker f` is at most `n`, and when `M` is not projective its projective
dimension is exactly one more than that of `ker f`. Iterating this along a resolution of `M`
by projective modules, `M` has projective dimension at most `k + 1` exactly when the image of
`F_{k+1} → F_k` is projective, whichever resolution is chosen.

A quotient of a direct sum of copies of a semisimple module `X` is a direct summand of it, so its
projective dimension is at most that of `X`. In particular, if `I` is a two-sided ideal with
`R ⧸ I` a semisimple ring, every module annihilated by `I` has projective dimension at most that
of `R ⧸ I`.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

variable {R : Type u} [Ring R]

end TauCeti

namespace ModuleCat

open CategoryTheory

universe u v

/-- Every module over a principal ideal ring without zero divisors has projective dimension at
most one. -/
instance hasProjectiveDimensionLE_one_of_isPrincipalIdealRing {R : Type u} [Ring R]
    [NoZeroDivisors R] [IsPrincipalIdealRing R] [Small.{v} R] (M : ModuleCat.{v} R) :
    HasProjectiveDimensionLE M 1 := by
  apply (forall_hasProjectiveDimensionLE_one_iff_projective_of_mono (ModuleCat.{v} R)).mpr ?_ M
  intro X Y f _ _
  have : Module.Free R X := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing f.hom
    ((ModuleCat.mono_iff_injective f).mp inferInstance)
  have : Module.Projective R X := Module.Projective.of_free
  exact ModuleCat.projective_of_categoryTheory_projective X

end ModuleCat
