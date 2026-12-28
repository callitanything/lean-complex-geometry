/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Abelian/Images.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Abelian.Images

/-!
# Kernels of projections onto abelian images and vanishing of abelian images

The projection of a morphism onto its abelian image has the same kernel as the morphism.
This identifies the first term of the kernel-image sequence without requiring the category
to be abelian. The construction complements `CategoryTheory.Limits.kernelFactorThruImage`,
which uses the categorical image rather than the kernel of the cokernel.

This file also records that the abelian image of a morphism vanishes whenever the morphism is zero
(`TauCeti.Abelian.isZero_abelianImage_of_eq_zero`), its target is zero
(`TauCeti.Abelian.isZero_abelianImage_of_isZero_tgt`), or its source is zero
(`TauCeti.Abelian.isZero_abelianImage_of_isZero_src`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti.Abelian

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {X Y : C}

/-- The abelian image of a zero morphism is a zero object. -/
lemma isZero_abelianImage_of_eq_zero {f : X ⟶ Y} [HasCokernel f] [HasKernel (cokernel.π f)]
    (hf : f = 0) : IsZero (CategoryTheory.Abelian.image f) :=
  have := cokernel.π_of_zero hf
  Limits.isZero_kernel_of_mono (cokernel.π f)

variable (f : X ⟶ Y) [HasCokernel f] [HasKernel (cokernel.π f)]

/-- The abelian image of a morphism with a zero target is a zero object. -/
lemma isZero_abelianImage_of_isZero_tgt (hY : IsZero Y) :
    IsZero (CategoryTheory.Abelian.image f) :=
  IsZero.of_mono (CategoryTheory.Abelian.image.ι f) hY

/-- The abelian image of a morphism with a zero source is a zero object. -/
lemma isZero_abelianImage_of_isZero_src (hX : IsZero X) :
    IsZero (CategoryTheory.Abelian.image f) :=
  isZero_abelianImage_of_eq_zero (hX.eq_of_src f 0)

variable [HasKernel f] [HasKernel (CategoryTheory.Abelian.factorThruImage f)]

end TauCeti.Abelian
