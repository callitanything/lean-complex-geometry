/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Abelian/Projective/Dimension/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Comparing projective dimensions, and subobjects of projectives

The projective dimension of an object `Y` is at most that of an object `X`, possibly in a
different abelian category, exactly when every bound `HasProjectiveDimensionLT X n` implies the
same bound on `Y` (`CategoryTheory.projectiveDimension_le_projectiveDimension_iff`). This compares
projective dimensions degree by degree without unfolding their definition as an infimum.

A fully faithful exact functor preserving projectives, out of an abelian category with enough
projectives, preserves and reflects strict projective-dimension bounds
(`CategoryTheory.Functor.hasProjectiveDimensionLT_obj_iff`) and hence preserves projective
dimension (`CategoryTheory.Functor.projectiveDimension_obj`).

In an abelian category with enough projectives, every object has projective dimension at most one
if and only if every subobject of a projective object is projective. This is the hereditary
condition, expressed using Mathlib's existing projective-dimension predicate.

A morphism `f` of projective objects shifts dimension by two between its kernel and its cokernel
(`CategoryTheory.hasProjectiveDimensionLT_cokernel_iff_kernel`).

A nonzero endomorphism `e` of a projective object `P` with `e ≫ e = 0`, exact in the middle of
`P ⟶ P ⟶ P`, has a cokernel of infinite projective dimension when `0` and `1` are the only
idempotents of `End P` (`CategoryTheory.not_hasProjectiveDimensionLT_cokernel_of_exact`).

If a morphism `g : X ⟶ Y` has projective kernel and projective target, and its cokernel has
projective dimension at most one, for instance in a hereditary abelian category, then `X` is
projective (`Quiver.Hom.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one`).

The chosen projective presentation `0 ⟶ ker π ⟶ P ⟶ X ⟶ 0` of an object is short exact
(`CategoryTheory.Projective.kernelShortComplex_shortExact`), and `ker π` is projective when the
object has projective dimension at most one.

When coproducts indexed by `ι` are exact, for instance for direct sums of modules, a coproduct of
objects of projective dimension at most `n` has projective dimension at most `n`
(`CategoryTheory.hasProjectiveDimensionLT_of_isColimit_cofan`). The index type is arbitrary, so
this also covers countable direct sums in a category of modules in any universe.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 4.2 (hereditary rings).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

/-- If `g : X ⟶ Y` has projective kernel and projective target, and its cokernel has projective
dimension at most one (for instance in an abelian category of projective dimension at most one),
then `X` is projective. -/
theorem _root_.Quiver.Hom.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one
    {X Y : C} (g : X ⟶ Y) [Projective (kernel g)] [Projective Y]
    [HasProjectiveDimensionLE (cokernel g) 1] : Projective X := by
  -- The image of `g` is a subobject of `Y` with quotient the cokernel of `g`, so it is projective,
  -- and `X` is an extension of it by `kernel g`.
  have : Projective (image g) := projective_iff_hasProjectiveDimensionLT_one.mpr
    ((ShortComplex.shortExact_image_ι_cokernel_π g).hasProjectiveDimensionLT_X₁ 1
      inferInstance inferInstance)
  have hS := ShortComplex.kernelSequence_exact g
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
    (hS.shortExact_factorThruImage.hasProjectiveDimensionLT_X₂ 1
      (inferInstanceAs (HasProjectiveDimensionLT (kernel g) 1))
      (inferInstanceAs (HasProjectiveDimensionLT (image g) 1)))

/-- A subobject of a projective object is projective if its quotient has projective dimension
at most one. -/
theorem projective_of_mono_of_hasProjectiveDimensionLE_one {X Y : C} (f : X ⟶ Y)
    [Mono f] [Projective Y] [HasProjectiveDimensionLE (cokernel f) 1] : Projective X :=
  have : Projective (kernel f) := (isZero_kernel_of_mono f).projective
  f.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one

variable (C) [EnoughProjectives C]

variable {C} in
/-- The short complex `ker π ⟶ P ⟶ X` of the chosen projective presentation `π : P ⟶ X`. -/
noncomputable abbrev Projective.kernelShortComplex (X : C) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X) (kernel.condition _)

variable {C} in
/-- The chosen projective presentation `0 ⟶ ker π ⟶ P ⟶ X ⟶ 0` is short exact. -/
theorem Projective.kernelShortComplex_shortExact (X : C) :
    (Projective.kernelShortComplex X).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

/-- Every object has projective dimension at most one precisely when every monomorphism into a
projective object has projective source. -/
theorem forall_hasProjectiveDimensionLE_one_iff_projective_of_mono :
    (∀ X : C, HasProjectiveDimensionLE X 1) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f] [Projective Y], Projective X :=
  ⟨fun h _ _ f _ _ ↦ have := h (cokernel f); projective_of_mono_of_hasProjectiveDimensionLE_one f,
    fun h X ↦
      -- Name both instances, so that instance search does not try the local hypothesis `h`.
      have : Projective (Projective.over X) := Projective.projective_over X
      have : Projective (kernel (Projective.π X)) := h (kernel.ι _)
      (Projective.kernelShortComplex_shortExact X).hasProjectiveDimensionLT_X₃ 1
        inferInstance inferInstance⟩

section Coproducts

variable {C} {ι : Type*} [HasColimitsOfShape (Discrete ι) C]
  [HasExactColimitsOfShape (Discrete ι) C]

end Coproducts

end CategoryTheory
