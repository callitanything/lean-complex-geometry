/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Complex/Conjugation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The real points of a conjugate-linear involution

A **conjugation** of a complex vector space `V` is a conjugate-linear map `K : V → V` with
`K ∘ K = id`, that is, a `starRingEnd ℂ`-semilinear self-map that is involutive.  Its **real
points** are the vectors it fixes.  They form a real subspace `TauCeti.realPoints K`, and the main
theorem of this file is that `V` is the complexification of that subspace: the canonical map

`ℂ ⊗[ℝ] realPoints K → V`, `c ⊗ₜ w ↦ c • w`

is a `ℂ`-linear isomorphism.  Conversely a complexification `ℂ ⊗[ℝ] W` carries the conjugation
`c ⊗ₜ w ↦ conj c ⊗ₜ w` (`TauCeti.tmulConj`), whose real points are the image of `W`.  So each of
the two constructions produces the other: a conjugation on `V` presents `V` as a complexification,
and a complexification carries a conjugation.  That is what makes conjugations the tool for
realizing an object over `ℝ`.

The canonical `TauCeti.realPointsEquiv` intertwines `TauCeti.tmulConj` with the original
conjugation `K`. For a chosen presentation `ℂ ⊗[ℝ] W ≃ₗ[ℂ] V`,
`LinearEquiv.conjugationOfComplexification` transports the existing tensor conjugation through
that equivalence. Its exact fixed locus is the image of the real inclusion. The equivariant
application is `Representation.IsRealForm.exists_isRealStructure`, downstream in
`TauCeti.RepresentationTheory.RealForm`.

Everything is stated for an arbitrary `V`; no finite-dimensionality is used anywhere.

## Main definitions

* `TauCeti.realPoints`: the real points of a conjugate-linear map, as a `Submodule ℝ V`.
* `TauCeti.conjRealPart` and `TauCeti.conjImaginaryPart`: the two parts a vector decomposes into,
  real points once `K` is involutive; `TauCeti.conjRealPart_def` and
  `TauCeti.conjImaginaryPart_def` are their defining formulas.
* `TauCeti.realPointsLift`: the canonical `ℂ`-linear map `ℂ ⊗[ℝ] realPoints K →ₗ[ℂ] V`.
* `TauCeti.realPointsEquiv`: that map as a `ℂ`-linear isomorphism, for involutive `K`.
* `TauCeti.tmulConj`: the conjugation `c ⊗ₜ w ↦ conj c ⊗ₜ w` of a complexification `ℂ ⊗[ℝ] W`.
* `TauCeti.realPart` and `TauCeti.imaginaryPart`: the two real coordinates of a vector of a
  complexification, bundled as `TauCeti.complexificationLinearEquivProd`;
  `TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart` reassembles it, and
  `TauCeti.complexification_ext` says the two coordinates determine the vector.
* `TauCeti.complexificationRealPointsEquiv`: the real-linear isomorphism `w ↦ 1 ⊗ₜ w` of `W` with
  the real points of `tmulConj W`, with inverse `TauCeti.realPart`.
* `LinearEquiv.conjugationOfComplexification`: the tensor conjugation transported through a
  complexification equivalence `ℂ ⊗[ℝ] W ≃ₗ[ℂ] V`.

## Main statements

* `TauCeti.conjRealPart_add_I_smul_conjImaginaryPart`: the decomposition
  `v = conjRealPart K v + I • conjImaginaryPart K v`, which holds for every conjugate-linear `K`.
  When `K` is involutive both parts lie in `TauCeti.realPoints K`, and the decomposition then
  makes `TauCeti.realPointsLift` surjective.
* `TauCeti.realPointsLift_injective`, `TauCeti.realPointsLift_surjective` and
  `TauCeti.realPointsEquiv`: **a complex vector space is the complexification of the real points of
  any conjugation on it.**
* `TauCeti.span_realPoints_eq_top`: the real points of an involutive conjugation span `V` over
  `ℂ`, so an identity between `ℂ`-linear or `ℂ`-bilinear maps may be checked on real vectors
  alone.
* `Function.Involutive.comp_eq_comp_iff_mapsTo_realPoints`: a `ℂ`-linear map from a space with an
  involutive conjugation to one with an arbitrary conjugate-linear map intertwines the two exactly
  when it carries the real points of the first into those of the second, so commuting with the
  two conjugations may be checked on real points.
* `TauCeti.finrank_realPoints`: the real points of a conjugation have `Module.finrank` over `ℝ`
  equal to `Module.finrank ℂ V`.  If `V` is infinite-dimensional, both sides are `0`, so this says
  nothing about the cardinal `Module.rank`.
* `TauCeti.exists_one_tmul_add_I_tmul`: every element of `ℂ ⊗[ℝ] W` is `1 ⊗ₜ w₁ + I ⊗ₜ w₂`; this
  is what makes the lift injective.
* `LinearMap.liftBaseChange_complex_injective_of_conj`: more generally, an injective real-linear
  map whose values a conjugate-linear map fixes induces an injective map on the complexification,
  for any real structure compatible with the complex one.
* `TauCeti.tmulConj_involutive`, `TauCeti.tmulConj_tmul`, `TauCeti.tmulConj_eq_self_iff` and
  `TauCeti.tmulConj_eq_self_iff_imaginaryPart_eq_zero`: the conjugation of a complexification and
  its real points, as the image of `W` and as the vectors with vanishing imaginary part.
* `TauCeti.realPointsEquiv_tmulConj` and `TauCeti.conjugationOfComplexification_realPointsEquiv`:
  the canonical real-descent equivalence identifies tensor conjugation with `K`.
* `TauCeti.tmulConj_baseChange`: that conjugation commutes with every base-changed map, which is
  what makes it equivariant for a base-changed action.
* `LinearMap.map_real_smul` and `LinearMap.map_ofReal_smul`: a conjugate-linear map is
  real-linear.
* `LinearEquiv.conjugationOfComplexification_apply_apply`: the transported conjugation sends
  `e u` to `e (tmulConj W u)`.
* `LinearEquiv.conjugationOfComplexification_eq_self_iff`,
  `LinearEquiv.conjugationOfComplexification_unique` and
  `LinearEquiv.conjugationOfComplexification_natural`: the transported conjugation fixes exactly
  the image of the real inclusion; a conjugate-linear map that fixes that image pointwise is the
  transported conjugation, with no condition on its other fixed vectors; and the transported
  conjugation commutes with complex-linear maps carrying the image of one real inclusion into
  another.

## Implementation notes

A conjugation is carried here as the two unbundled hypotheses `K : V →ₛₗ[starRingEnd ℂ] V` and
`Function.Involutive K`, rather than as a bundled structure.  `TauCeti.Hodge.Conjugation` already
bundles exactly this data, but it lives downstream in `TauCeti/Geometry/Hodge/`, so bundling here
would either duplicate it or invert the dependency between `TauCeti.LinearAlgebra` and
`TauCeti.Geometry`; a `TauCeti.Hodge.Conjugation` supplies the hypotheses below from its two
fields.  For the same reason `TauCeti.realPoints` asks only for the semilinear map: forming the
subspace needs no involutivity, and neither do `TauCeti.coe_realPoints`, the injectivity of
`TauCeti.realPointsLift`, or the forward direction of
`Function.Involutive.comp_eq_comp_iff_mapsTo_realPoints` (an intertwiner carries real points to
real points).  Recovering `V` from the real points does need it: involutivity of `K` is what makes
them recover `V`, both as their complexification (`TauCeti.realPointsEquiv`) and as their `ℂ`-span
(`TauCeti.span_realPoints_eq_top`), and so what lets preservation of real points detect
intertwiners (the reverse direction of the criterion, where only the source conjugation need be
involutive).

Mathlib's `realPart`/`imaginaryPart` decomposition of a star module over `ℂ` is the same
mathematics, but it reads the conjugation off the `Star` *instance* on `V`: `selfAdjoint.submodule`
and `realPart` both ask for `[StarAddMonoid V] [StarModule ℂ V]`, and `StarAddMonoid` already
carries involutivity.  Here the conjugation is instead a term `K` that `TauCeti.realPoints` and
`TauCeti.conjRealPart` are indexed by, because one `V` carries many conjugations and
`TauCeti.realPoints` is wanted before `K` is known to be involutive -- `TauCeti.realPointsLift` is
injective for every conjugate-linear `K`.  So the instance-borne spelling is not available here,
and a `TauCeti.Hodge.Conjugation`, or a `Representation.IsRealStructure`, hands its conjugation
over as a field rather than as an instance.

No definition here exposes its body: `TauCeti.mem_realPoints`, `TauCeti.coe_realPoints`,
`TauCeti.conjRealPart_def`, `TauCeti.conjImaginaryPart_def`, `TauCeti.realPointsLift_tmul`,
`TauCeti.realPointsEquiv_tmul`, `TauCeti.realPointsEquiv_symm_apply`, `TauCeti.tmulConj_tmul`,
`TauCeti.coe_tmulConj`, `TauCeti.realPart_tmul`, `TauCeti.imaginaryPart_tmul`,
`TauCeti.complexificationLinearEquivProd_apply`,
`TauCeti.complexificationLinearEquivProd_symm_apply` and
`LinearEquiv.conjugationOfComplexification_apply` are the characterizations a consumer works from.

The real scalar structure on `V` is Mathlib's `Module.complexToReal`, the one `Module ℂ V` induces,
so `r • v` and `(r : ℂ) • v` are definitionally equal and no scalar tower hypothesis is carried.
The injectivity argument `LinearMap.liftBaseChange_complex_injective_of_conj` is the exception: it
takes an arbitrary real structure with `IsScalarTower ℝ ℂ E`, so that it also serves spaces such
as `Matrix n n ℂ` whose real structure is not syntactically `Module.complexToReal`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42 (1977), §13.2, where the
  conjugation attached to an invariant form realizes a representation over `ℝ`.
-/

public section

open scoped TensorProduct

open Module (finrank)

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### The real points of a conjugate-linear map -/

variable {K : V →ₛₗ[starRingEnd ℂ] V}

/-! ### A complexification splits along `1` and `I` -/

/-- **Every element of `ℂ ⊗[ℝ] W` is `1 ⊗ₜ w₁ + I ⊗ₜ w₂`**: writing a complex scalar as
`x + y * I` with `x, y : ℝ` moves its two real coordinates into the second factor.  This is the
splitting `ℂ ⊗[ℝ] W ≅ W ⊕ I · W` in the form the injectivity argument below uses it. -/
theorem exists_one_tmul_add_I_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] (u : ℂ ⊗[ℝ] W) :
    ∃ w₁ w₂ : W, u = 1 ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂ := by
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left Complex.basisOneI u
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, Complex.coe_basisOneI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### Real-linear maps into the real points -/

section LiftBaseChange

variable {E W : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup W] [Module ℝ W]

end LiftBaseChange

/-! ### The complexification of the real points -/

/-! ### The conjugation of a complexification -/

section Complexification

variable (W : Type*) [AddCommGroup W] [Module ℝ W]

/-- The real-linear retraction `c ⊗ₜ w ↦ (re c) • w` of `w ↦ 1 ⊗ₜ w`. -/
noncomputable def realPart : ℂ ⊗[ℝ] W →ₗ[ℝ] W :=
  TensorProduct.lid ℝ W ∘ₗ Complex.reLm.rTensor W

/-- The real part of a pure tensor is its real scalar part acting on the vector. -/
@[simp]
theorem realPart_tmul (c : ℂ) (w : W) : realPart W (c ⊗ₜ[ℝ] w) = c.re • w := by
  simp [realPart]

/-- The real-linear map `c ⊗ₜ w ↦ (im c) • w`, reading off the coefficient of `I` in the splitting
`ℂ ⊗[ℝ] W ≅ W ⊕ I · W`. -/
noncomputable def imaginaryPart : ℂ ⊗[ℝ] W →ₗ[ℝ] W :=
  TensorProduct.lid ℝ W ∘ₗ Complex.imLm.rTensor W

/-- The imaginary part of a pure tensor is its imaginary scalar part acting on the vector. -/
@[simp]
theorem imaginaryPart_tmul (c : ℂ) (w : W) : imaginaryPart W (c ⊗ₜ[ℝ] w) = c.im • w := by
  simp [imaginaryPart]

/-- **Every element of `ℂ ⊗[ℝ] W` is `1 ⊗ₜ realPart W u + I ⊗ₜ imaginaryPart W u`.** -/
@[simp]
theorem one_tmul_realPart_add_I_tmul_imaginaryPart (u : ℂ ⊗[ℝ] W) :
    1 ⊗ₜ[ℝ] realPart W u + Complex.I ⊗ₜ[ℝ] imaginaryPart W u = u := by
  obtain ⟨w₁, w₂, rfl⟩ := exists_one_tmul_add_I_tmul u
  simp

/-- The real part of `c • u` is `re c • realPart W u - im c • imaginaryPart W u`. -/
@[simp]
theorem realPart_smul (c : ℂ) (u : ℂ ⊗[ℝ] W) :
    realPart W (c • u) = c.re • realPart W u - c.im • imaginaryPart W u := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u
  simp [TensorProduct.smul_tmul', sub_eq_add_neg]

/-- The imaginary part of `c • u` is `re c • imaginaryPart W u + im c • realPart W u`. -/
@[simp]
theorem imaginaryPart_smul (c : ℂ) (u : ℂ ⊗[ℝ] W) :
    imaginaryPart W (c • u) = c.re • imaginaryPart W u + c.im • realPart W u := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u
  simp [TensorProduct.smul_tmul', add_comm]

/-- Real-linear isomorphism `ℂ ⊗[ℝ] W ≃ₗ[ℝ] W × W` given by `(realPart, imaginaryPart)`. -/
noncomputable def complexificationLinearEquivProd : ℂ ⊗[ℝ] W ≃ₗ[ℝ] W × W where
  toFun u := (realPart W u, imaginaryPart W u)
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp
  invFun p := 1 ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2
  left_inv := one_tmul_realPart_add_I_tmul_imaginaryPart W
  right_inv p := by ext <;> simp

variable {W}

@[simp] theorem complexificationLinearEquivProd_apply (u : ℂ ⊗[ℝ] W) :
    complexificationLinearEquivProd W u = (realPart W u, imaginaryPart W u) := (rfl)

@[simp] theorem complexificationLinearEquivProd_symm_apply (p : W × W) :
    (complexificationLinearEquivProd W).symm p = 1 ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2 := (rfl)

variable {W' : Type*} [AddCommGroup W'] [Module ℝ W']

end Complexification

end TauCeti

namespace LinearEquiv

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℝ W]
  (e : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

open TauCeti

end LinearEquiv

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {K : V →ₛₗ[starRingEnd ℂ] V}

end TauCeti
