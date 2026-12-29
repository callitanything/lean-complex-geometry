/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/ExteriorPower/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Further results on exterior powers

This file records that the `d`th exterior power of a finite free module over a commutative ring
vanishes as soon as `d` exceeds the rank of the module, and that exterior powers of projective
modules are projective.

It then builds the surjection `exteriorPower.fromTensorPower : ⨂[R]^n M →ₗ[R] ⋀[R]^n M` that is
left inverse, up to the factor `n!`, to Mathlib's antisymmetrization
`exteriorPower.toTensorPower`: composing the antisymmetrization with it is `n! • id` on the exterior
power, while composing the two the other way round is the antisymmetrization operator
`∑_σ sgn(σ) σ` on the tensor power. Consequently the antisymmetrization is injective once
multiplication by `n!` is injective on the exterior power, for instance when `n!` is a unit in the
base ring, and its image is the image of that operator. That is the statement a Young
symmetrizer of a one-column shape consumes.

Finally, it describes images of exterior powers under induced maps: inside the exterior algebra,
the image of `⋀ⁿ M` under `f` is the `n`th power of the degree-one image of `f`, and over a field an
injective map embeds `⋀ⁿ V` with its binomial dimension, with no finiteness assumption since a
positive exterior power of an infinite-dimensional space is infinite-dimensional. Over a domain,
when the exterior power is torsion-free (for instance over a field), an exterior product with more
factors in a finitely generated submodule than its rank vanishes, and moving the remaining factors
by vectors of that submodule does not change the product.

## Main definitions

* `exteriorPower.fromTensorPower` is the canonical surjection of the tensor power onto the
  exterior power.
* `LinearEquiv.exteriorPower` is the equivalence of exterior powers induced by a linear
  equivalence.
## Main results

* `exteriorPower.mem_span_ιMulti`: every element of `⋀[R]^n M` is in the span of the
  decomposable vectors.
* `exteriorPower.coe_ιMulti_two`: in the exterior algebra, `m ∧ a` is the product `ι m * ι a`.
* `exteriorPower.eq_zero_of_finrank_lt` states that every element of `⋀[R]^d M` is zero when
  `Module.finrank R M < d`.
* `exteriorPower.instProjective`: exterior powers of projective modules are projective.
* `exteriorPower.fromTensorPower_comp_toTensorPower`: antisymmetrizing and projecting back is
  multiplication by `n!`, whence `exteriorPower.toTensorPower_injective`.
* `exteriorPower.ιMulti_family_eq_ιMulti`: the term of `exteriorPower.ιMulti_family R n v` at
  the only `n`-element subset of `Fin n` is the exterior product of `v`.
* `exteriorPower.ιMulti_ne_zero_iff`: over a field, an exterior product of vectors is nonzero
  exactly when the vectors are linearly independent.
* `exteriorPower.ιMulti_comp_ne_zero_of_eq_basis`: lifts along a linear map `g` of a basis of its
  target have a nonzero exterior product.
* `exteriorPower.ιMulti_append_subtype_ne_zero`: linearly independent families in two disjoint
  subspaces have a nonzero joint exterior product.
* `exteriorPower.toTensorPower_injective_of_flat`: antisymmetrization is injective for flat
  modules in every characteristic, without factorial invertibility.
* `exteriorPower.range_toTensorPower`: the image of the antisymmetrization is the image of the
  antisymmetrization operator on the tensor power.
* `exteriorPower.map_apply_ιMulti_two`, `exteriorPower.map_apply_map_of_comp_eq` and
  `exteriorPower.map_bijective`: the map induced by `f` sends a two-vector `u ∧ w` to
  `f u ∧ f w`, induced maps preserve commuting squares, and bijective maps induce bijections of
  exterior powers.
* `exteriorPower.exists_finite_mem_range_map`: every element of an exterior power comes from
  the exterior power of a finitely generated submodule.
* `exteriorPower.range_map_le_range_map` and `exteriorPower.exists_mem_range_map_of_directed`:
  the range of an induced map grows with the range of the linear map, so every element of an
  exterior power comes from one member of a directed family of maps whose ranges cover the module.
* `exteriorPower.exists_map_subtype_eq_of_directed`: for a directed family of subgroups covering a
  commutative group, every element of an exterior power of the group comes from an exterior power
  of one of the subgroups.
* `exteriorPower.map_smul_eq_pow_smul`: the map induced by `c • f` on the `n`th exterior power is
  `c ^ n` times the map induced by `f`.
* `exteriorPower.ofEq_ιMulti`: the identification of exterior powers of equal degree renumbers the
  factors of an exterior product, and `exteriorPower.coe_ιMulti_comp_cast` reads a renumbered
  exterior product in the exterior algebra.
* `Submodule.ιMulti_eq_zero_of_finrank_lt`: in a torsion-free exterior power over a domain, an
  exterior product vanishes when more of its factors than the rank of a finitely generated
  submodule lie in that submodule.
* `Submodule.ιMulti_eq_of_sub_mem`: in a torsion-free exterior power over a domain, an exterior
  product with at least `rank P` factors in a finitely generated submodule `P` is unchanged when
  its other factors are moved by vectors of `P`.
* `exteriorPower.toTensorPower_comp_map` and `exteriorPower.map_comp_fromTensorPower`: the
  antisymmetrization and the canonical surjection are natural in the module.
* `TauCeti.ExteriorAlgebra.ιMulti_comp_cast`: an exterior product in the exterior algebra is
  unchanged by renumbering its factors along `Fin.cast`, an empty part of an appended family can
  be dropped (`TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_left`,
  `TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right`), and
  `TauCeti.ExteriorAlgebra.ιMulti_comp_append` splits the image of an appended family;
  `TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast` multiplies two renumbered families, whose
  concatenation has the exterior product of the concatenation before renumbering
  (`TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast_eq`).
* `TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero`: an exterior product of a family indexed by `Fin n`
  with `n = 0` is `1`.
* `TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul`: exterior products of `i` and
  `j` vectors commute up to the scalar sign `(-1) ^ (j * i)`, and so do all elements of `⋀ⁱ M`
  and `⋀ʲ M` (`TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem`), also in front of a
  further factor (`ExteriorAlgebra.ιMulti_mul_ιMulti_mul_eq_neg_one_pow_smul`); elements of
  even degree are central (`TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even`).
* `TauCeti.ExteriorAlgebra.exteriorPower_map_map`: the image of `⋀ⁿ M` in the exterior algebra
  under the map induced by `f` is the `n`th power of the degree-one image of `f`; in particular
  that map preserves the exterior degree (`LinearMap.exteriorAlgebra_map_mem_exteriorPower`).
* `TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one` and
  `TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one`: the first exterior power consists of
  the vectors, and `ExteriorAlgebra.ιInv` recovers the vector from its image.
* `TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower` and `TauCeti.ExteriorAlgebra.wedgeLeft`:
  left multiplication by a vector carries `⋀ⁿ M` into `⋀ⁿ⁺¹ M`, packaged as the linear map
  `v ↦ m ∧ v` with values in degree `n + 1`; it squares to zero
  (`TauCeti.ExteriorAlgebra.wedgeLeft_comp_wedgeLeft`), and
  `TauCeti.ExteriorAlgebra.wedgeLeftₗ` is exterior multiplication as a bilinear map.
* `TauCeti.ExteriorAlgebra.exists_ne_zero_wedgeLeft_eq_zero`: over a field, exterior
  multiplication by a nonzero vector kills a nonzero `(k + 1)`-vector when `k < dim V`.
* `TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two`: a product of two vectors lies in
  `⋀² M`.
* `ExteriorAlgebra.ι_mul_ιMulti`: prepending a vector to a pure wedge in `ExteriorAlgebra R M`.
* `ExteriorAlgebra.basis_mem_exteriorPower`: every wedge-basis element `b.ExteriorAlgebra S`
  lies in `⋀[R]^S.card M`.
* `Module.Basis.exteriorAlgebra_repr_coe`: the coordinates of an element of `⋀ⁿ M` in the basis
  `b.ExteriorAlgebra` are its coordinates in the basis `b.exteriorPower n` at the index sets of
  cardinality `n`, and vanish at the others (`Module.Basis.exteriorAlgebra_repr_coe_of_card_ne`).
* `TauCeti.ExteriorAlgebra.linearMap_ext_exteriorPower` and
  `TauCeti.ExteriorAlgebra.linearMap_ext₂_exteriorPower`: semilinear and sesquilinear maps out of
  `ExteriorAlgebra R M` are determined on homogeneous exterior powers.
* `exteriorPower.not_finite_of_not_finite`: a positive exterior power of an infinite-dimensional
  vector space is infinite-dimensional.
* `TauCeti.exteriorPower.finrank_range_map`: over a field, the image of `⋀ⁿ V` under the map
  induced by an injective linear map has dimension `(dim V).choose n`.
* `TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero`: over a field, a vector lies in
  the span of a linearly independent family exactly when its product with the exterior product of
  the family vanishes.
* `TauCeti.exteriorPower.span_singleton_ιMulti_eq_top_of_span_eq_top`: the wedge of a spanning
  family of `n` vectors spans `⋀ⁿ M`; over a field, `n` vectors of an `n`-dimensional space span
  it exactly when their wedge spans its top exterior power
  (`TauCeti.exteriorPower.span_singleton_ιMulti_eq_top_iff`).

* `LinearEquiv.coe_exteriorPower_apply`: the exterior-algebra action of an induced equivalence.
* `exteriorPower.coe_eq_algebraMap_zeroEquiv`: the scalar empty-product coordinate in degree zero.
* `exteriorPower.ι_oneEquiv`: applying `ExteriorAlgebra.ι` to `exteriorPower.oneEquiv R M x`
  recovers `x` in `ExteriorAlgebra R M`.

## References

The results use Mathlib's exterior-power basis and dimension formula from
`Mathlib.LinearAlgebra.ExteriorPower.Basis`, by Sophie Morel and Daniel Morrison.
-/

public section

open scoped BigOperators TensorProduct

universe u w

variable {R : Type u} {M : Type w}

namespace exteriorPower

section Vanishing

variable [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]

end Vanishing

/-! ### Projectivity -/

section Projective

variable [CommRing R] [AddCommGroup M] [Module R M]

end Projective

/-! ### The exterior power as a quotient of the tensor power -/

section FromTensorPower

variable [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)

end FromTensorPower

/-! ### Exterior products of `n` vectors in degree `n` -/

section Family

variable [CommRing R] [AddCommGroup M] [Module R M]

end Family

/-! ### Exterior products over a field -/

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

end Field

/-! ### Induced maps -/

section Bijective

variable [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

end Bijective

/-! ### Antisymmetrization of flat modules -/

section Antisymmetrization

variable [CommRing R]

end Antisymmetrization

/-! ### Exterior powers of equal degree -/

section OfEq

variable [CommRing R] [AddCommGroup M] [Module R M]

end OfEq

end exteriorPower

/-! ### Exterior powers of linear equivalences -/

namespace LinearEquiv

variable [CommRing R] [AddCommGroup M] [Module R M] {N P : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- A linear equivalence `e : M ≃ N` induces an equivalence `⋀ⁿ M ≃ ⋀ⁿ N` of every exterior
power, sending `m₁ ∧ ⋯ ∧ mₙ` to `e m₁ ∧ ⋯ ∧ e mₙ` (`LinearEquiv.exteriorPower_apply_ιMulti`). The
inverse is the map induced by `e.symm`, so `LinearEquiv.exteriorPower_symm` holds by definition. -/
@[expose] noncomputable def exteriorPower (e : M ≃ₗ[R] N) (n : ℕ) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  .ofLinearMap (_root_.exteriorPower.map n e.toLinearMap)
    (_root_.exteriorPower.map n e.symm.toLinearMap)
    (by rw [← _root_.exteriorPower.map_comp]; simp)
    (by rw [← _root_.exteriorPower.map_comp]; simp)

/-- The underlying linear map is the map induced on exterior powers. -/
@[simp]
theorem exteriorPower_toLinearMap (e : M ≃ₗ[R] N) (n : ℕ) :
    (e.exteriorPower n).toLinearMap = _root_.exteriorPower.map n e.toLinearMap :=
  (rfl)

@[simp]
theorem exteriorPower_apply_ιMulti (e : M ≃ₗ[R] N) (n : ℕ) (m : Fin n → M) :
    e.exteriorPower n (_root_.exteriorPower.ιMulti R n m) =
      _root_.exteriorPower.ιMulti R n (e ∘ m) :=
  _root_.exteriorPower.map_apply_ιMulti e.toLinearMap m

@[simp]
theorem exteriorPower_symm (e : M ≃ₗ[R] N) (n : ℕ) :
    (e.exteriorPower n).symm = e.symm.exteriorPower n :=
  (rfl)

@[simp]
theorem exteriorPower_trans (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P) (n : ℕ) :
    (e.trans e').exteriorPower n = (e.exteriorPower n).trans (e'.exteriorPower n) :=
  toLinearMap_injective <| by
    simp only [coe_trans, exteriorPower_toLinearMap, _root_.exteriorPower.map_comp]

end LinearEquiv



/-! ### Exterior products with factors in a submodule -/

namespace Submodule

variable [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

end Submodule

namespace TauCeti

namespace ExteriorAlgebra

variable [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- Left multiplication by a vector raises the exterior degree by one: it carries the `n`-th
exterior power into the `(n + 1)`-th. -/
theorem ι_mul_mem_exteriorPower (m : M) {n : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) :
    _root_.ExteriorAlgebra.ι R m * x ∈ ⋀[R]^(n + 1) M := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) hx

/-- Exterior multiplication `v ↦ m ∧ v` by a vector `m`, from the `n`-th exterior power to the
`(n + 1)`-th. Mathlib's `exteriorPower.wedge R M 1 n` is the same product with values in degree
`1 + n`, which is not definitionally `n + 1`; this form composes with maps out of `⋀ⁿ⁺¹ M`. -/
def wedgeLeft (m : M) (n : ℕ) : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R m)).restrict fun _ hx ↦
    ι_mul_mem_exteriorPower m hx

/-- `wedgeLeft m n` is left multiplication by `ι R m` in the exterior algebra. -/
@[simp]
theorem coe_wedgeLeft_apply (m : M) (n : ℕ) (x : ⋀[R]^n M) :
    (wedgeLeft m n x : _root_.ExteriorAlgebra R M) = _root_.ExteriorAlgebra.ι R m * x :=
  (rfl)

/-- `wedgeLeft m n` prepends `m` to a wedge product of vectors: `m ∧ (v₀ ∧ ⋯ ∧ vₙ₋₁)`. -/
@[simp]
theorem wedgeLeft_ιMulti (m : M) (n : ℕ) (v : Fin n → M) :
    wedgeLeft m n (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti R (n + 1) (Fin.cons m v) := by
  ext
  simp [_root_.ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end Field

end ExteriorAlgebra

namespace exteriorPower

section

end

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

end exteriorPower

end TauCeti
