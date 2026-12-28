/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/HomologicalComplex/Projective/Dimension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.Split
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Projective cycles over a category of projective dimension at most one

Suppose every object of an abelian category has projective dimension at most one. Then subobjects
of projective objects are projective. For a homological complex, this makes the cycles and
boundaries of a projective term projective. When the incoming differential into a projective term
vanishes, its homology coincides with its cycles and is therefore projective as well. The quotient
of a term by its cycles embeds into the next term, so it too is projective when that next term is
projective.

These instances supply the projectivity hypotheses in the Künneth and universal coefficient
sequences. The instance `HomologicalComplex.isSplitMono_iCycles_of_projective` then splits the
inclusion of the cycles, supplying the splittings used by these sequences. No projectivity of
homology is required, and the complex can have any shape.

The condition is expressed using Mathlib's `CategoryTheory.HasProjectiveDimensionLE`, without
assuming the category has enough projectives. It holds for modules over a principal ideal domain
by `ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Sections 3.6 and 4.2.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  [∀ X : C, HasProjectiveDimensionLE X 1] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex C c) (i : ι)

/-- If every object has projective dimension at most one, the quotient of a term by its cycles is
projective when the next term is projective. Consequently the cycles split off the term. -/
instance projective_cokernel_iCycles_of_hasProjectiveDimensionLE_one
    [Projective (K.X (c.next i))] : Projective (cokernel (K.iCycles i)) :=
  projective_of_mono_of_hasProjectiveDimensionLE_one
    (cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _))

end HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C] [∀ X : C, HasProjectiveDimensionLE X 1]
  {α : Type*} [AddRightCancelSemigroup α] [One α] (K : ChainComplex C α) (n : α)

end ChainComplex
