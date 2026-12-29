/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Module/Equiv/SpanSingleton.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Ideal.Span

/-!
# Generators of a module isomorphic to the base ring

A generator of a module `N`, that is an element `x` with `span K {x} = ⊤`, is carried by a linear
isomorphism `N ≃ₗ[K] K` to a generator of the ideal `⊤`, that is to a unit of `K`
(`Submodule.span_image_linearEquiv`, `Ideal.span_singleton_eq_top`). So when `1` is the only unit
of the semiring `K`, as for `ZMod 2`, and one-sided inverses in `K` are inverses, a module
isomorphic to `K` has exactly one generator. This is what makes Thom classes with such
coefficients unique on every fibre, without any orientation.

Conversely, a linear functional `Ψ` on a module `N ≃ₗ[K] K` taking the value `1` on `x` makes `x`
a generator: `Ψ` factors through the isomorphism as multiplication by `Ψ (e⁻¹ 1)`, so `e x` is a
unit of `K` and `a ↦ a • x` is bijective.

## Main results

* `LinearEquiv.span_singleton_apply_eq_top_iff`: a linear equivalence carries generators to
  generators.
* `LinearEquiv.span_singleton_eq_top_iff_isUnit`: an element of a module isomorphic to the base
  ring generates it exactly when its image is a unit.
* `LinearEquiv.span_singleton_eq_top_iff_surjective`: a functional on such a module generates its
  dual exactly when it is surjective.
* `LinearEquiv.span_singleton_tmul_eq_top_iff`: a pure tensor generates a tensor product of two
  modules isomorphic to the base ring exactly when both factors generate.
* `LinearEquiv.exists_units_smul_eq_of_span_singleton_eq_top`: any two generators of a module
  isomorphic to the base ring differ by a unit.
* `LinearEquiv.eq_of_span_singleton_eq_top`: a module isomorphic to a Dedekind-finite semiring
  (for instance a commutative one) whose only unit is `1` has a single generator.
* `LinearEquiv.bijective_smul_of_isUnit_apply`: an element carried to a unit of the base ring
  generates freely.
* `LinearEquiv.isUnit_apply_of_apply_eq_one`, `LinearEquiv.bijective_smul_of_apply_eq_one`: an
  element on which a linear functional takes the value `1` is carried to a unit, and generates
  freely.
* `LinearEquiv.bijective_toSpanSingleton_of_span_eq_top`: a generator of a module isomorphic to the
  base ring is a basis.
* `LinearMap.span_singleton_apply_eq_top_of_leftInverse`: a linear map between modules isomorphic
  to the base ring which has a left inverse carries generators to generators.
* `LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top`: any linear map between
  modules isomorphic to the base ring reflects generators.
* `LinearMap.eq_id_of_apply_eq_self`: over a domain, an endomorphism of a module isomorphic to the
  base ring which fixes a nonzero element is the identity.

An endomorphism of a module isomorphic to the base ring is right multiplication by an element in
coordinates, which is how the last result is proved. The last two results are used to compare top
and local homology of manifolds, where local homology is a copy of the coefficient ring.
-/

public section

namespace LinearEquiv

/-- A linear equivalence carries generators to generators: `e x` spans the codomain if and only if
`x` spans the domain. -/
theorem span_singleton_apply_eq_top_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) {x : M} :
    Submodule.span R {e x} = ⊤ ↔ Submodule.span R {x} = ⊤ := by
  rw [← Set.image_singleton, Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]

end LinearEquiv

namespace LinearMap

/-- **An endomorphism of a module isomorphic to the base ring fixing a nonzero element is the
identity**, over a domain: in coordinates it is right multiplication by an element `a`, and
`t * a = t` with `t ≠ 0` forces `a = 1`. -/
theorem eq_id_of_apply_eq_self {R M : Type*} [Semiring R] [IsDomain R] [AddCommMonoid M]
    [Module R M] (T : M →ₗ[R] M) (e : M ≃ₗ[R] R) {x : M} (hx : x ≠ 0) (hTx : T x = x) :
    T = LinearMap.id := by
  set T' : R →ₗ[R] R := e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  have hT' (t : R) : T' t = t * T' 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hT'e (y : M) : T' (e y) = e (T y) := by simp [T']
  -- `T' 1 = 1`, by cancelling the nonzero coordinate of `x`.
  have h1 : T' 1 = 1 := by
    have h := hT'e x
    rw [hTx, hT'] at h
    exact mul_left_cancel₀ ((LinearEquiv.map_ne_zero_iff e).2 hx) (h.trans (mul_one (e x)).symm)
  ext y
  apply e.injective
  rw [← hT'e, hT', h1, mul_one, LinearMap.id_apply]

end LinearMap
