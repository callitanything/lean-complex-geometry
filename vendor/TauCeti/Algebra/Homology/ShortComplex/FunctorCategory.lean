/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ShortComplex/FunctorCategory.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Exactness in functor categories

A short complex of functors into an abelian category is exact if and only if its
value at each object is exact. This allows sectionwise exact sequences of
presheaves to be sheafified using exactness of sheafification.

For functors to abelian groups, objectwise exactness is exactness of sequences of group
homomorphisms (`CategoryTheory.ShortComplex.exact_iff_forall_function_exact` and
`CategoryTheory.ShortComplex.shortExact_of_forall_function_exact`), so an additive functor into
such a functor category is exact once it sends exact sequences to objectwise exact sequences
(`CategoryTheory.Functor.preservesFiniteLimits_and_preservesFiniteColimits_of_function_exact`).

Additive functors are stable under extensions: when the source category has binary biproducts,
the middle term of an exact sequence `F' ⟶ F ⟶ F''` with `F'` and `F''` additive is additive.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (declarations `New.Variety.exact_of_app` and
  `New.Variety.shortExact_of_app`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  `CategoryTheory.ShortComplex.exact_iff_forall_function_exact`,
  `CategoryTheory.ShortComplex.shortExact_of_forall_function_exact` and
  `CategoryTheory.Functor.preservesFiniteLimits_and_preservesFiniteColimits_of_function_exact` are
  adapted from these declarations.
-/

public section

open CategoryTheory.Limits

universe w

namespace CategoryTheory.ShortComplex

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]

/-- Exactness of a short complex in an abelian functor category is objectwise. -/
lemma exact_iff_evaluation (S : ShortComplex (J ⥤ C)) :
    S.Exact ↔ ∀ j, (S.map ((evaluation J C).obj j)).Exact := by
  have h : JointlyFaithful (fun j ↦ (evaluation J C).obj j) :=
    ⟨fun h ↦ NatTrans.ext (funext h)⟩
  exact h.jointlyReflectsIsomorphisms.exact_iff S

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

end CategoryTheory.Functor
