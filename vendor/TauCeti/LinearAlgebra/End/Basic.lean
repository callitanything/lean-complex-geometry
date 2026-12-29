/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/End/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Algebra.Equiv
import TauCeti.Algebra.Group.Semiconj

/-!
# Basic facts about module endomorphisms

A nontrivial endomorphism semiring forces the underlying module to be nontrivial. Together with
Mathlib's converse instance, this identifies nontriviality on the two sides without assumptions on
the endomorphism semiring beyond nontriviality itself.

A vector on which every endomorphism of a list acts by the same scalar `z` is acted on by their
product through `z ^ l.length` (`Module.End.list_prod_apply_eq_pow_smul`).

An endomorphism of a torsion-free module over a domain some power of which is a scalar other than
one has no nonzero fixed vectors (`TauCeti.injective_one_sub_of_pow_eq_smul_one`).

Rescaling an involution by a scalar `μ` with `μ * μ = 1` gives an endomorphism squaring to `1`
(`Module.End.smul_mul_smul_self_eq_one`).

A finite nontrivial module has more than one endomorphism (`Module.End.one_lt_natCard`).

Of two endomorphisms conjugate by a linear equivalence, one squares to `κ • 1` exactly when the
other does (`Module.End.mul_self_eq_smul_one_iff_of_forall_apply_eq`).

Scalar restriction of endomorphisms is packaged as a ring homomorphism, with identity, product,
power and nilpotence compatibility (`Module.End.restrictScalarsRingHom`).

An endomorphism acting as a scalar `a` from a monoid acting on the module has `k`-th power acting
as `a ^ k` (`Module.End.pow_apply_eq_pow_smul`), so it is `1` once `a ^ k = 1`
(`Module.End.pow_eq_one_of_apply_eq_smul`). Pointwise, if `S x = c • x` then `(S ^ k) x = c ^ k • x`
(`Module.End.pow_apply_of_eq_smul`). Rescaling an `n`-th root endomorphism `T ^ n = 1` by the
inverse of an `n`-th root of unity `ζ : Rˣ` gives `(↑ζ⁻¹ • T) ^ n = 1`
(`Module.End.inv_smul_pow_eq_one`).

Applying `T ^ (a + b)` is applying `T ^ b` and then `T ^ a` (`Module.End.pow_add_apply`). For a
`T`-invariant submodule `p`, once a power of `T` maps a vector into `p`, so do all higher powers
(`Module.End.pow_apply_mem_of_le`), and if `T ^ k` fixes a vector modulo `p`, so does every
`T ^ (k * j)` (`Module.End.pow_mul_apply_sub_mem`).

Iterates of endomorphisms intertwined by a semilinear map are intertwined
(`Module.End.pow_apply_of_comp_eq`), and a linear map intertwining `T` and `T'` intertwines
`T - c` and `T' - c` for every scalar `c`
(`Module.End.sub_algebraMap_comp_eq_comp_sub_algebraMap`). An additive map intertwining `u` and
`u'` intertwines the powers of `u - 1` and `u' - 1` (`Module.End.map_pow_sub_one_apply`). An
endomorphism commuting with `f` preserves the kernel of every power of `f`
(`Module.End.apply_mem_ker_pow_of_commute`), one commuting with `f` and `g` preserves
`ker (f ^ k) ⊓ ker (g ^ m)`
(`Module.End.apply_mem_ker_pow_inf_ker_pow_of_commute`), and the restriction of `f` to an
`f`-stable submodule killed by `f ^ k` has `k`-th power zero
(`Module.End.restrict_pow_eq_zero_of_le_ker`). Every linear map intertwines multiplication by a
central scalar (`LinearMap.comp_smulLeft`).

A submodule fixed pointwise by an endomorphism `f` is invariant under `f`
(`Submodule.le_comap_of_fixed`). If `f` maps `p` into `p ⊔ q` and leaves `q` invariant, then so
does each power of `f` (`Submodule.le_comap_pow_of_le_comap_sup`), and a submodule invariant
under `T` is invariant under `T - c` for every scalar `c` (`Submodule.le_comap_sub_algebraMap`).
A submodule invariant under two endomorphisms is invariant under their difference
(`Module.End.invtSubmodule_inf_invtSubmodule_le_invtSubmodule_sub`).
-/

public section

namespace TauCeti

end TauCeti

namespace Module.End

section RestrictScalars

variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
  [Module R M] [Module S M] [LinearMap.CompatibleSMul M M R S]

end RestrictScalars

/-- `μ • g` squares to `1` for an involution `g` and `μ * μ = 1`. -/
theorem smul_mul_smul_self_eq_one {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {g : Module.End R M} (hg : Function.Involutive g) {μ : R} (hμ : μ * μ = 1) :
    (μ • g) * (μ • g) = 1 := by
  rw [smul_mul_smul_comm, hμ, one_smul]
  exact LinearMap.ext hg

end Module.End

namespace Submodule

end Submodule

namespace Module.End

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (f g : End R V)

end Module.End
