/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Exact/KernelCokernelPair.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Kernel–cokernel pairs

A *kernel–cokernel pair* in a category with zero morphisms is a pair of composable morphisms
`X ⟶ Y ⟶ Z` with zero composite in which the first morphism is a kernel of the second **and**
the second is a cokernel of the first. Following Bühler, the first morphism of such a pair is
called its *inflation* and the second its *deflation*. Quillen exact structures are, by
definition, isomorphism-closed classes of such pairs, so this file supplies the objects an
`ExactStructure` will range over, together with the calculus those axioms are stated in.

The point of the notion is that it makes sense in an arbitrary additive category: neither
kernels nor cokernels are assumed to exist, so the two universal properties are asserted
explicitly rather than read off from ambient (co)completeness. In a balanced preadditive
category with homology the notion coincides with Mathlib's
`CategoryTheory.ShortComplex.ShortExact`; that comparison is
`TauCeti.isKernelCokernelPair_iff_shortExact`.

## Main definitions

* `TauCeti.IsKernelCokernelPair`: the predicate on a `CategoryTheory.ShortComplex` saying that
  its two morphisms form a kernel–cokernel pair. Its noncomputable accessors
  `TauCeti.IsKernelCokernelPair.fIsKernel` and `TauCeti.IsKernelCokernelPair.gIsCokernel`
  produce the two universal properties.
* `TauCeti.IsKernelCokernelPair.lift` and `TauCeti.IsKernelCokernelPair.desc`: the two
  factorizations, with their defining equations and their uniqueness.
* `TauCeti.IsKernelCokernelPair.splittingOfSection`: the splitting of a kernel–cokernel pair
  determined by a section of its deflation.

## Main results

* `TauCeti.IsKernelCokernelPair.of_iso` and `TauCeti.isKernelCokernelPair_iff_of_iso`: the
  class of kernel–cokernel pairs is closed under isomorphism of short complexes, as an exact
  structure requires.
* `TauCeti.IsKernelCokernelPair.map`: a functor preserving the two relevant (co)limits carries
  kernel–cokernel pairs to kernel–cokernel pairs, and
  `TauCeti.IsKernelCokernelPair.of_map`: a fully faithful functor reflects them.
* `TauCeti.IsKernelCokernelPair.op`, `TauCeti.isKernelCokernelPair_op_iff` and
  `TauCeti.isKernelCokernelPair_unop_iff`: the notion is self-dual, which is what makes the
  Bühler axioms transport to the opposite category.
* `TauCeti.IsKernelCokernelPair.isPushout_of_isZero`: the square of the deflation of a
  kernel–cokernel pair against a zero object is a pushout, by
  `CategoryTheory.IsPushout.of_isColimit_cokernelCofork`.
* `TauCeti.IsKernelCokernelPair.of_isIso_f_of_isZero` and
  `TauCeti.IsKernelCokernelPair.of_isIso_g_of_isZero`: an isomorphism is both an inflation and
  a deflation.
* `TauCeti.IsKernelCokernelPair.of_splitting` and
  `TauCeti.IsKernelCokernelPair.of_hasBinaryBiproduct`: split short complexes, in particular
  `X₁ ⟶ X₁ ⊞ X₂ ⟶ X₂`, are kernel–cokernel pairs. These are the conflations of the split
  exact structure.
* `TauCeti.IsKernelCokernelPair.biprod`: a direct sum of kernel–cokernel pairs is a
  kernel–cokernel pair.
* `TauCeti.IsKernelCokernelPair.hasHomology`: with a zero object, a kernel–cokernel pair has
  homology, with no balancedness or (co)completeness assumption. A kernel–cokernel pair with
  homology is short exact in any category with zero morphisms
  (`TauCeti.IsKernelCokernelPair.shortExact`), so every conflation of an exact category is.
* `TauCeti.isKernelCokernelPair_iff_shortExact`: in a balanced preadditive category the
  kernel–cokernel pairs among the short complexes with homology are exactly the short exact
  ones. These are the conflations of the canonical exact structure on an abelian category.
## Implementation notes

`IsKernelCokernelPair` is a `Prop` whose fields are `Nonempty` universal properties, following
`CategoryTheory.IsPushout`. A class of conflations must be a class in the set-theoretic sense,
so membership has to be a proposition; the universal properties are recovered by choice, which
is harmless because `CategoryTheory.Limits.IsLimit` is a subsingleton.

`of_isIso_f_of_isZero` and `of_isIso_g_of_isZero` are proved directly rather than deduced from
`CategoryTheory.ShortComplex.Splitting.ofIsIsoOfIsZero` and its sibling together with
`of_splitting`, which would need a preadditive category with a zero object. The direct proofs
are no longer, and they keep these two statements — Bühler's axiom E0, that an isomorphism is
both an inflation and a deflation — in the same bare `CategoryTheory.Limits.HasZeroMorphisms`
generality as the rest of the core API. For the same reason `of_hasBinaryBiproduct` and
`biprod` are stated for a bare `CategoryTheory.Limits.HasZeroMorphisms` category with the
biproducts they mention: Mathlib's `CategoryTheory.Limits.biprod.isKernelSndKernelFork` and
its siblings already provide the witnesses there, so routing through `of_splitting` would
gratuitously assume a preadditive category with a zero object.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69,
  <https://arxiv.org/abs/0811.1480>. Definition 2.1 and Remarks 2.2–2.8 fix the notion of a
  kernel–cokernel pair and the axioms an exact structure imposes on a class of them.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] {S S₁ S₂ : ShortComplex C}

/-- A short complex `S : X₁ ⟶ X₂ ⟶ X₃` is a **kernel–cokernel pair** when `S.f` is a kernel of
`S.g` and `S.g` is a cokernel of `S.f`. This is Bühler's notion of a kernel–cokernel pair; the
conflations of a Quillen exact structure are an isomorphism-closed class of these. -/
structure IsKernelCokernelPair (S : ShortComplex C) : Prop where
  /-- `S.f` is a kernel of `S.g`. -/
  nonempty_fIsKernel : Nonempty (IsLimit (KernelFork.ofι S.f S.zero))
  /-- `S.g` is a cokernel of `S.f`. -/
  nonempty_gIsCokernel : Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))

namespace IsKernelCokernelPair

/-- The universal property exhibiting `S.f` as a kernel of `S.g`. -/
noncomputable def fIsKernel (h : IsKernelCokernelPair S) :
    IsLimit (KernelFork.ofι S.f S.zero) :=
  h.nonempty_fIsKernel.some

/-- The universal property exhibiting `S.g` as a cokernel of `S.f`. -/
noncomputable def gIsCokernel (h : IsKernelCokernelPair S) :
    IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  h.nonempty_gIsCokernel.some

/-- The inflation of a kernel–cokernel pair is a monomorphism. -/
theorem mono_f (h : IsKernelCokernelPair S) : Mono S.f :=
  mono_of_isLimit_fork h.fIsKernel

/-- The deflation of a kernel–cokernel pair is an epimorphism. -/
theorem epi_g (h : IsKernelCokernelPair S) : Epi S.g :=
  epi_of_isColimit_cofork h.gIsCokernel

section Factorizations

variable {A : C}

/-- The factorization through the kernel `S.f` of a morphism into `S.X₂` killed by `S.g`. -/
noncomputable def lift (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    A ⟶ S.X₁ :=
  (KernelFork.IsLimit.lift' h.fIsKernel k hk).val

/-- The kernel factorization `lift` satisfies `lift ≫ S.f = k`. -/
@[reassoc (attr := simp)]
theorem lift_f (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    h.lift k hk ≫ S.f = k :=
  (KernelFork.IsLimit.lift' h.fIsKernel k hk).property

end Factorizations

open ZeroObject in
/-- **A kernel–cokernel pair has homology** in a category with a zero object: the cycles are the
first term, the opcycles are the last term, and the homology is zero. -/
theorem hasHomology [HasZeroObject C] (h : IsKernelCokernelPair S) : S.HasHomology := by
  have := h.mono_f
  have := h.epi_g
  have hlift : h.fIsKernel.lift (KernelFork.ofι S.f S.zero) = 𝟙 S.X₁ :=
    Fork.IsLimit.hom_ext h.fIsKernel (by simp)
  have hdesc : h.gIsCokernel.desc (CokernelCofork.ofπ S.g S.zero) = 𝟙 S.X₃ :=
    Cofork.IsColimit.hom_ext h.gIsCokernel (by simp)
  have hepi : Epi (h.fIsKernel.lift (KernelFork.ofι S.f S.zero)) := by
    rw [hlift]; exact (inferInstance : Epi (𝟙 S.X₁))
  have hmono : Mono (h.gIsCokernel.desc (CokernelCofork.ofπ S.g S.zero)) := by
    rw [hdesc]; exact (inferInstance : Mono (𝟙 S.X₃))
  exact .mk'
    { left :=
        { K := S.X₁
          H := 0
          i := S.f
          π := 0
          wi := S.zero
          hi := h.fIsKernel
          wπ := comp_zero
          hπ := CokernelCofork.IsColimit.ofEpiOfIsZero _ hepi (isZero_zero C) }
      right :=
        { Q := S.X₃
          H := 0
          p := S.g
          ι := 0
          wp := S.zero
          hp := h.gIsCokernel
          wι := zero_comp
          hι := KernelFork.IsLimit.ofMonoOfIsZero _ hmono (isZero_zero C) }
      iso := Iso.refl _
      comm := by simp }

/-- A kernel–cokernel pair with homology is a short exact short complex. -/
theorem shortExact [S.HasHomology] (h : IsKernelCokernelPair S) : S.ShortExact := by
  -- The cycles factor through the kernel `S.f`, which the opcycles projection kills.
  refine .mk' (S.exact_iff_iCycles_pOpcycles_zero.2 ?_) h.mono_f h.epi_g
  rw [← h.lift_f S.iCycles S.iCycles_g, Category.assoc, S.f_pOpcycles, comp_zero]

/-- A short complex whose first morphism is an isomorphism and whose last object is zero is a
kernel–cokernel pair: an isomorphism is an inflation. -/
theorem of_isIso_f_of_isZero (S : ShortComplex C) [IsIso S.f] (h₃ : IsZero S.X₃) :
    IsKernelCokernelPair S where
  nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofι' _ _ fun k _ => ⟨k ≫ inv S.f, by simp⟩⟩
  nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofEpiOfIsZero _ inferInstance h₃⟩

end IsKernelCokernelPair

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] {S : ShortComplex C}

namespace IsKernelCokernelPair

end IsKernelCokernelPair

end Preadditive

end TauCeti
