/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/GrothendieckGroup/Abelian.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Monomorphisms
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.CategoryTheory.Exact.KernelCokernelPair
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Abelian `K₀` of an essentially small abelian category

The abelian Grothendieck group `TauCeti.AbelianK0 C` of an essentially small abelian category `C`
is the free abelian group on the isomorphism classes of objects modulo the relations
`[X₂] = [X₁] + [X₃]`, one for each short exact sequence `X₁ ⟶ X₂ ⟶ X₃`.

It is *not* a second presentation: it is defined as the exact `K₀` of the canonical exact
structure `TauCeti.ExactStructure.abelian C`, whose conflations are exactly the short exact short
complexes. The whole exact-`K₀` API therefore applies verbatim, along the identification
`TauCeti.AbelianK0.toExactK0`; what this file adds is the same API phrased in terms of
`CategoryTheory.ShortComplex.ShortExact` instead of conflations, functoriality under the exactness
hypothesis appropriate to abelian categories, and the calculus of kernels and cokernels which is
available here but not in a general exact category.

The last point is the substance of the file. Because an abelian category factors every morphism,
an arbitrary `f : X ⟶ Y` — with no monomorphism or epimorphism hypothesis whatsoever — satisfies
`[X] - [Y] = [ker f] - [coker f]` in `AbelianK0 C`; see
`TauCeti.AbelianK0.of_sub_of_eq_of_kernel_sub_of_cokernel`. The proof splits `f` through its
coimage and its image and uses that the two agree.

## Main definitions

* `TauCeti.AbelianK0 C`: abelian `K₀`, with class map `TauCeti.AbelianK0.of`, defined as the exact
  `K₀` of `TauCeti.ExactStructure.abelian C`.
* `TauCeti.AbelianK0.toExactK0`: the identification of abelian `K₀` with that exact `K₀`, along
  which the exact-`K₀` API transfers.
* `TauCeti.AbelianK0.AdditiveInvariant C G`: a function on objects which is additive on short exact
  sequences, and `TauCeti.AbelianK0.lift` the bijection between such invariants and homomorphisms
  out of `K₀`.
* `TauCeti.AbelianK0.map` and `TauCeti.AbelianK0.mapEquiv`: functoriality for an additive functor
  preserving finite limits and finite colimits, and invariance under an additive equivalence.
* `TauCeti.AbelianK0.fromSplit`: the canonical comparison out of split `K₀`.

## Main results

* `TauCeti.AbelianK0.of_shortExact`: the defining relation, with
  `TauCeti.AbelianK0.of_eq_add_of_cokernel` and `TauCeti.AbelianK0.of_eq_of_kernel_add` its
  consequences for a monomorphism and for an epimorphism.
* `TauCeti.AbelianK0.of_sub_of_eq_of_kernel_sub_of_cokernel`: for *every* morphism `f : X ⟶ Y`,
  `[X] - [Y] = [ker f] - [coker f]`.
* `TauCeti.AbelianK0.lift`: the universal property. Invariants additive on short exact
  sequences correspond bijectively to homomorphisms `AbelianK0 C →+ G`.
* `TauCeti.AbelianK0.map_comp_fromSplit`: naturality of the comparison out of split `K₀` in an
  exact functor.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Section 6.1.2, where `K₀` of an abelian category and its universal property for invariants
  additive on short exact sequences are stated.
* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69, Section 13.2,
  for the canonical exact structure whose exact `K₀` this is.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' w'' v v' v'' u u' u''

variable (C : Type u) [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

namespace AbelianK0

variable {C}

section HomExt

variable {G : Type*} [AddMonoid G]

end HomExt

variable {G : Type*} [AddCommGroup G]

section KernelCokernel

variable {X Y Z : C}

end KernelCokernel

variable (C) in
/-- An additive invariant for abelian `K₀`: a function on objects of `C`, additive on short exact
sequences. These are exactly the data that factor through `TauCeti.AbelianK0 C`; see
`TauCeti.AbelianK0.lift`. It is then constant on isomorphism classes
(`TauCeti.AbelianK0.AdditiveInvariant.map_iso`). -/
@[ext]
structure AdditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on an object. -/
  obj : C → G
  /-- The value on the middle term of a short exact sequence is the sum of the outer values. -/
  map_shortExact : ∀ ⦃S : ShortComplex C⦄, S.ShortExact → obj S.X₂ = obj S.X₁ + obj S.X₃

omit [EssentiallySmall.{w} C] in
/-- An additive invariant for abelian `K₀` is additive on every object property `P` (in particular
on `⊤`). -/
lemma AdditiveInvariant.isAdditiveOn (a : AdditiveInvariant C G) (P : ObjectProperty C) :
    P.IsAdditiveOn a.obj :=
  (ObjectProperty.isAdditiveOn_iff P a.obj).2 fun _ hS _ _ _ ↦ a.map_shortExact hS

section Functoriality

variable {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end Functoriality

section Comparison

variable (C)

variable {C}

end Comparison

end AbelianK0

end TauCeti
