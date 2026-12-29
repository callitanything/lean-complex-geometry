/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/TensorProduct/Quotient.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic

/-!
# Cokernels commute with tensor products, heterobasically

Tensoring is right exact: for a linear map `f : M' → M` and a module `N`, the cokernel of
`f ⊗ 𝟙 N` is `(M ⧸ range f) ⊗ N`. Mathlib proves this over a commutative ring, as the exactness
of the tensored pair (`rTensor_exact`) and as the isomorphism `LinearMap.rTensor.equiv`. When
`M'` and `M` are modules over an `R`-algebra `A` and `f` is `A`-linear, the comparison isomorphism
is `A`-linear for the module structure of `TensorProduct.AlgebraTensorModule` on the left factor,
and this file records that heterobasic form.

For the cokernel `M ⧸ rM = QuotSMulTop r M` of multiplication by a scalar `r`, the base change
`A ⊗[R] (M ⧸ rM)` is the cokernel of multiplication by the image of `r` on `A ⊗[R] M`. When `r`
maps to `0` in `A` that cokernel is all of `A ⊗[R] M`, so the base change of the quotient map
`M → M ⧸ rM` is bijective (`QuotSMulTop.baseChange_mkQ_bijective`), and `A ⊗[R] M` is finitely
generated over `A` as soon as `M ⧸ rM` is finitely generated over `R`
(`QuotSMulTop.finite_baseChange`). For `R = ℤ` and a ring `A` of characteristic `ℓ`, this says
that `A ⊗[ℤ] M` only depends on `M ⧸ ℓM`, and is finitely generated when `M ⧸ ℓM` is finite
(`TauCeti.finite_baseChange_of_finite_quotSMulTop`), even when `M` is not finitely generated.

For a map of modules over a commutative ring, the same right exactness identifies scalar
extension of its cokernel with the cokernel of its scalar extension. This is the module form of
Stacks Project, Lemma 10.12.10, [Tag 00DF](https://stacks.math.columbia.edu/tag/00DF).

The heterobasic version is what identifies the base change of a module presented by generators
and relations over a noncommutative algebra `A` with the module presented by the base-changed
relations, for instance the rationalisation of a module over an integral group ring `ℤ_p[G]`.

## Main definitions

* `TensorProduct.AlgebraTensorModule.quotientRangeTensorEquiv`: the `A`-linear
  isomorphism `(M ⧸ range f) ⊗[R] N ≃ₗ[A] (M ⊗[R] N) ⧸ range (f ⊗ 𝟙 N)`.
* `TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul`: the `S`-linear isomorphism
  `N ⊗[R] (R ⧸ I) ≃ N ⧸ I S • N` for an `S`-module `N`.
* `LinearMap.cokernelBaseChangeEquiv`: the `S`-linear isomorphism
  `S ⊗[R] cokernel f ≃ₗ[S] cokernel (S ⊗[R] f)`.
* `TensorProduct.quotTensorQuotEquivQuotSup`: the `R`-linear isomorphism
  `(R ⧸ I) ⊗[R] (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J)`, with its values on representatives.
* `TensorProduct.quotTensorQuotEquivQuotQuot`: for `I • M ≤ P`, the `R ⧸ I`-linear isomorphism
  `(R ⧸ I) ⊗[R] (M ⧸ P) ≃ₗ[R ⧸ I] (M ⧸ I • M) ⧸ (P ⧸ I • M)`, with its values on representatives.
* `TauCeti.submoduleQuotSMulOrderIso`: the order isomorphism between the `R`-submodules of
  `M ⧸ I • M` and the `R ⧸ I`-submodules of `(R ⧸ I) ⊗[R] M`;
  `TauCeti.one_tmul_mem_submoduleQuotSMulOrderIso_iff` says that `1 ⊗ x` lies in the
  submodule attached to `N` exactly when the class of `x` lies in `N`.

## Main results

* `IsBaseChange.quotient_iff`: scalar change to `R ⧸ I` is equivalent to surjectivity with
  kernel `I • M`.
* `TensorProduct.quotientScalarEquiv`: compare tensor products over `R / I` and `R` when
  both factors carry the quotient action, with pure-tensor and naturality laws.
* `TensorProduct.quotient_tensor_bijective` and `TensorProduct.quotient_map_tensor_bijective`:
  tensoring a quotient map is bijective when the quotient ideal kills the other factor.
* `TensorProduct.exists_one_tmul_eq`: every element of `(R ⧸ I) ⊗ M` is `1 ⊗ x`.
* `TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq`: `1 ⊗ x` vanishes in
  `(R ⧸ (r)) ⊗ M` exactly when `x` is a multiple of `r`.
* `TensorProduct.surjective_piRight_comp_mkSemilinear` and
  `TensorProduct.exact_smul_piRight_comp_mkSemilinear`: the reduction `x ↦ (1 ⊗ x_i)_i` of a finite
  product `Π i, M i` modulo an ideal is onto, and modulo `(r)` its kernel is `r` times the product.
* `TensorProduct.ker_mk_one_of_surjective`: if `R → S` is surjective with kernel `I`, then
  `x ↦ 1 ⊗ x` from `M` to `S ⊗[R] M` has kernel `I M`.
* `TensorProduct.mk_one_bijective_of_ker_le_annihilator`: if `R → S` is surjective and its
  kernel annihilates `M`, then `x ↦ 1 ⊗ x` is a bijection `M → S ⊗[R] M`.
* `LinearMap.cokernel_baseChange_square` and
  `LinearMap.liftQ_baseChange_comp_cokernelBaseChangeEquiv_symm`: `cokernelBaseChangeEquiv` is
  compatible with the quotient maps and with maps induced out of the cokernel.
* `LinearMap.exact_lTensor_quotient_span_singleton`: if `a : M → N` and `b : N → M` compose in
  both orders to multiplication by `r`, and `r` is regular on `M`, then the reductions of `b` and
  `a` modulo `r` form an exact pair.
* `LinearMap.exact_lTensor_of_ker_eq_span_singleton`: the same exactness after scalar extension
  to any quotient of `R` by `(r)`, such as the residue field of a discrete valuation ring.
* `LinearMap.exact_comp_baseChange_quotient_span_singleton`: under the same hypotheses, with `r`
  regular on `R` and `N` projective, the `R ⧸ (r)`-duals of these reductions form an exact pair.
* `LinearMap.baseChange_quotient_eq_zero_iff`: the base change of a linear map to `R ⧸ J`
  vanishes exactly when its range lies in `J` times its target.
* `TensorProduct.AlgebraTensorModule.ker_rTensor_mkQ`: the kernel of the tensored
  quotient map `mkQ ⊗ 𝟙 N` is the range of `f ⊗ 𝟙 N`.
* `TensorProduct.AlgebraTensorModule.rTensor_mkQ_surjective`: the tensored quotient map
  is surjective.
* `TensorProduct.AlgebraTensorModule.ker_lTensor_mkQ_smul_top` and
  `TensorProduct.AlgebraTensorModule.ker_rTensor_mkQ_smul_top`: tensoring the quotient map by a
  scalar on either factor has kernel the multiples of that scalar.
* `TensorProduct.AlgebraTensorModule.tensorQuotientEquiv_comp_lTensor_mapQ`: Mathlib's
  `M ⊗[R] (N ⧸ n) ≃ (M ⊗[R] N) ⧸ (M ⊗ n)` is natural in the pair `(N, n)`.
* `TensorProduct.AlgebraTensorModule.range_lTensor_subtype_smul_top_le`: the image of
  `N ⊗[R] I M` in `N ⊗[R] M` lies in `J (N ⊗[R] M)` when `I S ≤ J`.
* `Submodule.baseChange_eq_top_iff_subsingleton`: the extension of scalars of `p ≤ M` to `A` is
  all of `A ⊗[R] M` exactly when `A ⊗[R] (M ⧸ p) = 0`.
* `Submodule.rTensor_mkQ_bijective`: if `p.subtype.rTensor N = 0`, then `p.mkQ.rTensor N` is
  bijective.
* `QuotSMulTop.baseChange_mkQ_bijective`: if `r` maps to `0` in `A`, the base change of
  `M → M ⧸ rM` to `A` is bijective.
* `QuotSMulTop.finite_baseChange`: if `r` maps to `0` in `A` and `M ⧸ rM` is finitely generated,
  then so is `A ⊗[R] M`.
* `TauCeti.finite_baseChange_of_finite_quotSMulTop`: in characteristic `ℓ`, `k ⊗_ℤ V` is finitely
  generated over `k` when `V ⧸ ℓV` is finite.
* `LinearMap.exact_smul_lTensor`, `LinearMap.exact_smul_rTensor`: tensoring preserves exactness of
  `(r • ·)` followed by a surjective linear map.
* `LinearMap.lTensor_bijective_of_exact_smul`, `LinearMap.rTensor_bijective_of_exact_smul`: a
  reduction modulo `r` becomes bijective after tensoring with a module killed by `r`.

## References

* [ShortProof]: `grh-lean`,
  https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207,
  file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.tensorPush_quotient_ne_zero`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Source of the generalized quotient-bijectivity
  criterion `Submodule.rTensor_mkQ_bijective`.

## Attribution

`LinearMap.exact_smul_lTensor`, `LinearMap.exact_smul_rTensor`,
`LinearMap.lTensor_bijective_of_exact_smul`, and `LinearMap.rTensor_bijective_of_exact_smul` are
adapted from `New.Variety.IsReductionMod.lTensor` and `New.Variety.IsReductionMod.bijective_rTensor`
in `src/Lib/PadicComparison/Descent/TestCategory.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

end TensorProduct

namespace TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}

variable {R : Type*} [CommRing R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

end TensorProduct

namespace LinearMap

open TensorProduct

end LinearMap

namespace TensorProduct.AlgebraTensorModule

open LinearMap

section Surjective

variable {R A M N : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N]

end Surjective

variable {R A M M' N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup N] [Module R N]

end TensorProduct.AlgebraTensorModule

namespace TensorProduct.AlgebraTensorModule

open LinearMap
open scoped Pointwise

variable {R S N M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup M] [Module R M]

end TensorProduct.AlgebraTensorModule

namespace TensorProduct.AlgebraTensorModule

/-! ### Naturality of `tensorQuotientEquiv` -/

section Semiring

variable {R : Type*} (A B : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] (M : Type*) [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

end Semiring

variable {R : Type*} (A B : Type*) [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {N N' : Type*} [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommGroup N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

end TensorProduct.AlgebraTensorModule

namespace LinearMap

open TensorProduct

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Cokernels commute with scalar extension.** The scalar extension of the cokernel of an
`R`-linear map is canonically the cokernel of its scalar extension. No flatness hypothesis is
needed. -/
noncomputable def cokernelBaseChangeEquiv (f : M →ₗ[R] N) :
    S ⊗[R] (N ⧸ range f) ≃ₗ[S] (S ⊗[R] N) ⧸ range (f.baseChange S) :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv S R S (range f) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      rw [range_baseChange, Submodule.baseChange]
      ext x
      constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨y, rfl⟩)

end LinearMap

namespace Submodule

variable {R M : Type*} (A : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Ring A]
  [Algebra R A]

end Submodule

namespace QuotSMulTop

open LinearMap TensorProduct
open scoped Pointwise

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

end QuotSMulTop

namespace TauCeti

open scoped TensorProduct

end TauCeti

namespace TensorProduct

open LinearMap

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

end TensorProduct

namespace TensorProduct

section QuotientScalars

variable {R : Type*} [CommRing R] (I : Ideal R)

variable {M M' N N' : Type*}
  [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
  [AddCommGroup M'] [Module R M'] [Module (R ⧸ I) M'] [IsScalarTower R (R ⧸ I) M']
  [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]
  [AddCommGroup N'] [Module R N'] [Module (R ⧸ I) N'] [IsScalarTower R (R ⧸ I) N']

end QuotientScalars

end TensorProduct

namespace TauCeti

variable {R : Type*} (M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)

end TauCeti

namespace IsBaseChange

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (I : Ideal R)
  [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] (f : M →ₗ[R] N)

end IsBaseChange

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

end Submodule

section ReductionMod

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {r : R}

end ReductionMod
