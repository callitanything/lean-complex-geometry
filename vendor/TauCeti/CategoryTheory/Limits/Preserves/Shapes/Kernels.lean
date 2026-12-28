/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/Preserves/Shapes/Kernels.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernels and cokernels under a functor preserving them

For a functor `F` preserving the kernel of `f`, the value of `F` on `kernel f` is the kernel of
`F.map f` (Mathlib's `PreservesKernel.iso`), so it vanishes when `F.map f` is a monomorphism;
dually for cokernels. If `F` sends a short complex `S` to a short exact one in a balanced
preadditive category, then `F` sends the comparison map `S.X₁ ⟶ kernel S.g` to an isomorphism.

## Main results

* `CategoryTheory.Functor.isZero_obj_kernel_of_mono_map`: `F.obj (kernel f)` vanishes if
  `F.map f` is a monomorphism.
* `CategoryTheory.Functor.isZero_obj_cokernel_of_epi_map`: `F.obj (cokernel f)` vanishes if
  `F.map f` is an epimorphism.
* `CategoryTheory.Functor.isIso_map_kernelLift_of_shortExact`: `F.map (kernel.lift S.g S.f _)`
  is an isomorphism if `S.map F` is short exact.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]

section HasZeroMorphisms

variable [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- If `F` preserves the kernel of `f` and `F.map f` is a monomorphism, then `F` sends the kernel
of `f` to a zero object. -/
lemma isZero_obj_kernel_of_mono_map {X Y : C} (f : X ⟶ Y) [HasKernel f]
    [PreservesLimit (parallelPair f 0) F] [Mono (F.map f)] : IsZero (F.obj (Limits.kernel f)) :=
  (isZero_kernel_of_mono (F.map f)).of_iso (PreservesKernel.iso F f)

/-- If `F` preserves the cokernel of `f` and `F.map f` is an epimorphism, then `F` sends the
cokernel of `f` to a zero object. -/
lemma isZero_obj_cokernel_of_epi_map {X Y : C} (f : X ⟶ Y) [HasCokernel f]
    [PreservesColimit (parallelPair f 0) F] [Epi (F.map f)] : IsZero (F.obj (cokernel f)) :=
  (isZero_cokernel_of_epi (F.map f)).of_iso (PreservesCokernel.iso F f)

end HasZeroMorphisms

variable [Preadditive D] [Balanced D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

end CategoryTheory.Functor
