/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Determinant/Line.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Ray
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Determinant lines of modules and of linear maps

The *determinant line* of a module `V` of rank `n` is its top exterior power `⋀ⁿ V`
(`TauCeti.detLine`). For a finite free module it is free of rank one. A linear isomorphism
`e : V ≃ W` induces an isomorphism of determinant lines sending `v₁ ∧ ⋯ ∧ vₙ` to
`e v₁ ∧ ⋯ ∧ e vₙ` (`LinearEquiv.detLineCongr`), functorially. More generally, any linear map
`f : V → W` between modules of the same rank induces `det f : det V → det W` by the
exterior-power functor (`LinearMap.detLineMap`), with no scalar chosen; between
finite-dimensional spaces over a field it is bijective exactly when `f` is. A module of rank zero
has determinant line canonically `R`, the empty wedge product going to `1`
(`TauCeti.detLineEquivOfFinrankEqZero`).

The determinant line of a linear map `f : M → N` is
`det (ker f) ⊗ (det (coker f))^*` (`LinearMap.detLine`), with the cokernel `N ⧸ range f`. When
kernel and cokernel are finite-dimensional, for example for a Fredholm operator, it is a line
(`LinearMap.finrank_detLine`). Orientations of moduli spaces in Morse and Floer theory are
orientations of these lines for the linearized operators: as the operator varies, kernel and
cokernel jump, but the determinant lines fit together into a line bundle, a construction not
carried out here. This file sets up the pointwise object:

* an isomorphism `f.detLine ≃ R` when `f` is bijective (`LinearMap.detLineEquivOfBijective`), and
  `f.detLine ≃ det (ker f)` when `f` is surjective (`LinearMap.detLineEquivOfSurjective`);
* the isomorphism `f.detLine ≃ g.detLine` induced by isomorphisms of kernels and of cokernels
  (`LinearMap.detLineCongrKerCoker`);
* the transport of determinant lines along a commuting square whose horizontal sides are linear
  isomorphisms (`LinearMap.detLineCongr`), which is how a change of trivialization acts.

An automorphism of a free module acts on its determinant line by its determinant
(`LinearEquiv.detLineCongr_apply_eq_det_smul`). Consequently, automorphisms `e₁` of the source and
`e₂` of the target of `f` commuting with `f` act on the determinant line of `f` by
`det k₁ * (det k₂)⁻¹`, where `k₁` and `k₂` are the automorphisms they induce on the kernel and on
the cokernel (`LinearMap.detLineCongr_apply_eq_det_smul`). If a unit `c` acts by multiplication
on both the source and the target of `f`, the induced transport of the determinant line of `f` is
multiplication by `c ^ ind f`, with `ind f = dim (ker f) - dim (coker f)`
(`LinearMap.detLineCongr_apply_of_forall_eq_smul`). For `c = -1` this is the sign
`(-1) ^ (dim (ker f) + dim (coker f))` (`LinearMap.detLineCongr_neg_apply`); for instance, complex
conjugation of a connection acts on its imaginary-valued deformations, and on the determinant line
of the real deformation operator, by this sign. This application to charge conjugation in
Seiberg–Witten theory follows [Taubes, *SW ⇒ Gr*] and [Morgan, *The Seiberg–Witten equations*];
the linear algebra itself is standard.

An isomorphism between modules with bases `b` and `b'` sends the exterior product of `b` to the
determinant of its matrix in these bases times the exterior product of `b'`
(`LinearEquiv.detLineCongr_eq_det_toMatrix_smul`).

## Main definitions

* `TauCeti.detLine R V`: the top exterior power `⋀[R]^(finrank R V) V`.
* `LinearMap.detLineMap f h`: the map `det V → det W` induced by `f : V →ₗ[R] W` when
  `h : dim V = dim W`.
* `LinearEquiv.detLineCongr`: the isomorphism of determinant lines induced by `V ≃ₗ[R] W`.
* `TauCeti.detLineEquivOfFinrankEqZero`: the determinant line of a rank-zero module is `R`.
* `LinearMap.detLine f`: the determinant line `det (ker f) ⊗ (det (N ⧸ range f))^*` of `f`.
* `LinearMap.detLineEquivOfBijective`: the determinant line of a bijective map is `R`.
* `LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul`: the element `1` of the
  determinant line of a bijective map is the empty exterior product of the kernel tensored with
  the trivialization of the determinant line of the cokernel.
* `LinearMap.detLineEquivOfSurjective`: the determinant line of a surjective map is that of its
  kernel.
* `LinearMap.detLineCongrKerCoker`: the isomorphism of determinant lines induced by isomorphisms
  of kernels and of cokernels.
* `LinearMap.detLineCongr`: transport of determinant lines along a commuting square.
* `LinearMap.detLineCongrOfEq`: the identification of the determinant lines of equal maps.
* `LinearMap.instNegRayDetLine`, `LinearMap.instInvolutiveNegRayDetLine`: the opposite orientation
  of the determinant line of `f`, as `Module.Ray`'s negation, found by instance search.

## Main results

* `TauCeti.finrank_detLine`: the determinant line of a free module has rank one (for a module that
  is not finite, by the `finrank = 0` convention).
* `TauCeti.instInvertibleDetLine`: the determinant line of a finite free module is an invertible
  module.
* `TauCeti.ι_mul_coe_detLine_eq_zero`: a vector times an element of `det M` vanishes in the
  exterior algebra of a finite free module `M`, and so do their images under any linear map
  (`TauCeti.map_ι_mul_map_coe_detLine_eq_zero`).
* `TauCeti.exists_detLine_coe_eq_ιMulti`: an exterior product of `dim V` vectors, counted through
  any `n = dim V`, is an element of `det V`; over a field, for independent vectors it is a nonzero
  element at which some functional is `1` (`TauCeti.exists_detLine_coe_eq_ιMulti_and_apply_eq_one`).
* `TauCeti.exteriorPower.alternatingMapLinearEquiv_bijective`: over a field, a nonzero alternating
  `n`-form on an `n`-dimensional space with values in a line induces an isomorphism of the top
  exterior power onto the line.
* `LinearMap.detLineMap_id`, `LinearMap.detLineMap_comp`: functoriality of the induced maps;
  `LinearEquiv.detLineMap_toLinearMap`: for an isomorphism it is `LinearEquiv.detLineCongr`.
* `LinearMap.detLineMap_eq_det_toMatrix_smul`: the determinant of the matrix of `f` is the scalar
  by which `det f` relates exterior products of bases.
* `LinearMap.detLineMap_apply_eq_det_smul`: an endomorphism acts on the determinant line by its
  determinant.
* `LinearMap.detLineMap_bijective_iff`: for finite-dimensional spaces over a field, `det f` is
  bijective iff `f` is.
* `LinearEquiv.detLineCongr_refl`, `LinearEquiv.detLineCongr_trans`,
  `LinearEquiv.detLineCongr_symm`: the induced isomorphisms are functorial.
* `LinearEquiv.detLineCongr_apply_eq_det_smul`: an automorphism acts on the determinant line by
  its determinant.
* `LinearEquiv.rTensor_detLineCongr_apply_eq_det_smul`: two isomorphisms `V ≃ W` induce
  isomorphisms of determinant lines, tensored with any module, differing by the determinant of the
  change.
* `LinearEquiv.detLineCongr_neg_apply`: negation acts on the determinant line by
  `(-1) ^ finrank R V`.
* `LinearEquiv.detLineCongr_symm_dualMap_apply_eq_det_symm_smul`,
  `LinearEquiv.lTensor_detLineCongr_symm_dualMap_apply`: an automorphism `e` acts on the dual of
  the determinant line, and on the dual factor of `X ⊗ (det W)^*`, by `det e⁻¹`.
* `LinearEquiv.tensorProductCongr_detLineCongr_apply_eq_det_smul`: automorphisms `e` of `V` and
  `e'` of `W` act on `det V ⊗ (det W)^*` by `det e * (det e')⁻¹`.
* `LinearEquiv.tensorProductCongr_detLineCongr_symm`,
  `LinearEquiv.tensorProductCongr_detLineCongr_trans`: the transport of `det V ⊗ (det W)^*` along
  isomorphisms of `V` and of `W` is functorial.
* `LinearMap.finrank_detLine`: the determinant line of a linear map between vector spaces has
  dimension one (for an infinite-dimensional kernel or cokernel, by the `finrank = 0`
  convention).
* `LinearMap.detLineCongr_refl`, `LinearMap.detLineCongr_trans` and `LinearMap.detLineCongr_symm`:
  transport along commuting squares is functorial.
* `LinearMap.detLineCongrOfEq_eq_detLineCongr`: the identification of the determinant lines of
  equal maps is transport along the commuting square of identities.
* `LinearMap.detLineCongrOfEq_rfl`, `LinearMap.detLineCongrOfEq_trans` and
  `LinearMap.detLineCongrOfEq_symm`: the identifications of the determinant lines of equal maps are
  functorial.
* `LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq`: identifying there and back is the identity.
* `LinearMap.detLineEquivOfBijective_detLineCongrOfEq`: for equal bijective maps, that
  identification commutes with the identifications of the determinant lines with the scalars.
* `LinearMap.detLineCongrOfEq_detLineCongr`, and `LinearMap.map_detLineCongrOfEq_map_detLineCongr`
  for orientations: transport along commuting squares commutes with the identifications of the
  determinant lines of equal maps.
* `LinearMap.detLineCongr_congr`: transport along a commuting square depends only on its
  isomorphisms.
* `LinearMap.detLineCongr_apply_eq_det_smul`: automorphisms of source and target act on the
  determinant line by the determinant on the kernel times the inverse determinant on the cokernel.
* `LinearMap.detLineCongr_apply_of_forall_eq_smul`: multiplication by a unit `c` on source and
  target acts on the determinant line by `c ^ ind f`.
* `LinearMap.detLineCongr_neg_apply`: negation of source and target acts on the determinant line
  by `(-1) ^ (dim (ker f) + dim (coker f))`.
* `LinearMap.detLineCongrKerCoker_refl`, `LinearMap.detLineCongrKerCoker_trans` and
  `LinearMap.detLineCongrKerCoker_symm`: the isomorphisms induced on kernels and cokernels are
  functorial.
* `LinearMap.detLineEquivOfBijective_detLineCongrKerCoker`: for bijective maps, the isomorphism
  induced by isomorphisms of kernels and cokernels respects the trivializations.
* `LinearMap.detLineEquivOfSurjective_detLineCongr` and
  `LinearMap.detLineCongr_detLineEquivOfSurjective_symm`: for surjective maps, transport along a
  commuting square is transport of the kernel lines.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996) (charge conjugation).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
* D. Quillen, *Determinants of Cauchy–Riemann operators over a Riemann surface*,
  Funct. Anal. Appl. **19** (1985), 31–34.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]

/-- The **determinant line** of a module `V` of rank `n`: its top exterior power `⋀ⁿ V`. For a
finite free module it is free of rank one (`TauCeti.finrank_detLine`). -/
abbrev detLine : Type _ := ⋀[R]^(finrank R V) V

namespace exteriorPower

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

end exteriorPower

end TauCeti

namespace LinearMap

open TauCeti

variable {R : Type*} [CommRing R] {V W U : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The map of determinant lines `det V → det W` induced by a linear map `f : V → W` between
modules of the same rank: the exterior-power functor applied to `f`, sending `v₁ ∧ ⋯ ∧ vₙ` to
`f v₁ ∧ ⋯ ∧ f vₙ` (`LinearMap.detLineMap_ιMulti`). For an isomorphism it is
`LinearEquiv.detLineCongr` (`LinearEquiv.detLineMap_toLinearMap`). -/
def detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W) :
    detLine R V →ₗ[R] detLine R W :=
  (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· W) h)).toLinearMap ∘ₗ exteriorPower.map _ f

/-- Under the inclusion of determinant lines into exterior algebras, `LinearMap.detLineMap` is the
algebra map induced by `f`. -/
@[simp]
theorem coe_detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W) (x : detLine R V) :
    (f.detLineMap h x : ExteriorAlgebra R W) = ExteriorAlgebra.map f x := by
  rw [detLineMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply]
  exact exteriorPower.coe_map _ x

end LinearMap

namespace LinearEquiv

open TauCeti

variable {R : Type*} [CommRing R] {V W U : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The isomorphism of determinant lines `det V ≃ det W` induced by a linear isomorphism
`e : V ≃ W`. It sends `v₁ ∧ ⋯ ∧ vₙ` to `e v₁ ∧ ⋯ ∧ e vₙ` (`LinearEquiv.detLineCongr_ιMulti`). As a
linear map it is `LinearMap.detLineMap` (`LinearEquiv.detLineMap_toLinearMap`). -/
def detLineCongr (e : V ≃ₗ[R] W) : detLine R V ≃ₗ[R] detLine R W :=
  (e.exteriorPower _).trans (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· W) e.finrank_eq))

/-- For an isomorphism, the induced map of determinant lines is `LinearEquiv.detLineCongr`. -/
@[simp]
theorem detLineMap_toLinearMap (e : V ≃ₗ[R] W) (h : finrank R V = finrank R W) :
    e.toLinearMap.detLineMap h = (detLineCongr e).toLinearMap := by
  rw [LinearMap.detLineMap, detLineCongr, LinearEquiv.coe_trans, exteriorPower_toLinearMap]

/-- The function underlying `LinearEquiv.detLineCongr e` is that of `LinearMap.detLineMap` applied
to `e`, so the `LinearMap.detLineMap` lemmas apply to it. -/
theorem coe_detLineCongr_eq_detLineMap (e : V ≃ₗ[R] W) :
    ⇑(detLineCongr e) = ⇑(e.toLinearMap.detLineMap e.finrank_eq) := by
  rw [detLineMap_toLinearMap, LinearEquiv.coe_toLinearMap]

/-- Under the inclusion of the determinant line into the exterior algebra,
`LinearEquiv.detLineCongr` is the algebra map induced by `e`. -/
@[simp]
theorem coe_detLineCongr (e : V ≃ₗ[R] W) (x : detLine R V) :
    (detLineCongr e x : ExteriorAlgebra R W) = ExteriorAlgebra.map e.toLinearMap x := by
  rw [coe_detLineCongr_eq_detLineMap, LinearMap.coe_detLineMap]

section TensorProductCongr

variable {V' W' W'' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
  [AddCommGroup W''] [Module R W'']

end TensorProductCongr

end LinearEquiv

namespace TauCeti

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

section Field

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

end Field

end TauCeti

namespace LinearMap

section DetLineMap

open TauCeti

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

end DetLineMap

section Field

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

end Field

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

section CommRing

variable {M' N' M'' N'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup M''] [Module R M''] [AddCommGroup N''] [Module R N''] {f : M →ₗ[R] N}

end CommRing

section Field

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

end Field

section Orientation

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end Orientation

end LinearMap

end

end
