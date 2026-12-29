/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Trace/Idempotent.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.PicardGroup

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.PID
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The trace of an endomorphism whose square is a multiple of itself

An endomorphism `f` of a finite free module over a principal ideal domain satisfying
`f * f = a • f` acts on its range as multiplication by `a`, and that range is again finite free, so
the trace of `f` is `a` times the rank of its range. Over a field with `a ≠ 0` this says that
`a⁻¹ • f` is a projection with the same range as `f`; when `a = 0`, the map `f` squares to zero,
hence is nilpotent and traceless. Over an arbitrary domain the range of `f` need not be free, but
the formula for the trace of `f` survives, because both sides can be computed over the field of
fractions.

This is the standard device for pinning down the scalar in an *essential idempotence* identity
`c * c = a • c` in a finite-dimensional algebra: compute the trace of multiplication by `c` in
two ways, once from the identity and once from a basis. Mathlib has the idempotent case
(`LinearMap.IsProj.trace`, together with `IsIdempotentElem.isProj_range`); this file removes the
normalisation, which is exactly what makes the identity usable when the scalar is the unknown.

Over a commutative local ring the idempotent case survives without the field hypothesis: the range
and the kernel of an idempotent endomorphism of a finite free module are direct summands, hence
free, so its trace is the rank of its range. This is what computes a trace modulo a power of a
maximal ideal.

On a rank-two module over a commutative ring with trivial Picard group (in particular over any
field, local ring, semilocal ring, principal ideal domain, or unique factorization domain), an
idempotent of trace one has invertible range and kernel, hence free of rank one, so it is the
projection `diag(1, 0)` in a basis adapted to the two.

## Main statements

* `TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`: over a principal ideal domain, if
  `c * c = a • c` and `f` preserves the range of `c`, then `trace (c * f) = a * trace (f|range c)`.
  Taking `c` to be the action of a quasi-idempotent of a group algebra computes the character of
  its image.
* `TauCeti.LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker`: the kernel counterpart,
  `tr ((a - c) f) = a tr (f | ker c)`, valid also when `a = 0`.
* `TauCeti.LinearMap.trace_eq_mul_finrank_range`: over a domain, if `f * f = a • f`, then
  `trace f = a * finrank (range f)`. Over a principal ideal domain this is the case `f = 1` of the
  first statement, and the general case follows over the field of fractions.
* `LinearMap.trace_eq_finrank_range_of_isIdempotentElem`: over a local ring, the trace of
  an idempotent endomorphism of a finite free module is the rank of its range.
* `LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq`: over a commutative
  ring with trivial Picard group, an endomorphism of a rank-two module is an idempotent of trace
  one if and only if it is the projection `diag(1, 0)` in some basis.
* `Matrix.IsIdempotentElem.trace_eq_rank`: over a local ring, the trace of an idempotent matrix
  is its rank.
* `Matrix.IsIdempotentElem.trace_eq_zero_iff`: over a domain of characteristic zero, an
  idempotent matrix has trace zero if and only if it is zero.
* `TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one`: for an involution `σ` of a finite
  free module, `2 rank ker (1 + σ) = rank M - tr σ` in `R`, applying the above to `f = 1 + σ`,
  whose square is `2 f`.
* `TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one`: the companion
  `2 rank ker (1 - σ) = rank M + tr σ` in `R`, for the involution `-σ`.
* `TauCeti.LinearMap.trace_eq_finrank_ker_one_sub_sub_finrank_ker_one_add_of_sq_eq_one`: if
  `2 ≠ 0` in `R` and `M` is finite free, then `tr σ = rank ker (1 - σ) - rank ker (1 + σ)` in `R`,
  from the splitting `TauCeti.End.finrank_ker_one_sub_add_finrank_ker_one_add_of_sq_eq_one` of the
  rank of `M` between the two eigenspaces.
* `TauCeti.LinearMap.three_mul_finrank_ker_one_add_add_sq_of_pow_three_eq_one`: for `υ ^ 3 = 1`,
  `3 rank ker (1 + υ + υ²) = 2 rank M - tr υ - tr υ²`, applying it to `f = 1 + υ + υ²`, whose square
  is `3 f`.

The three formulas of the form `n rank ker f = …` hold in any domain `R` and need no hypothesis on
the characteristic: when `2`, respectively `3`, vanishes in `R`, the essentially idempotent `f` is
nilpotent and both sides are zero. They are identities between ranks cast into `R`: in
characteristic `p` they determine the rank of the kernel modulo `p` when `p` does not divide the
coefficient `n`, and say nothing about it when `p` divides `n`. The trace formula for an involution
needs `2 ≠ 0`.
-/

public section

namespace TauCeti

open Module

section PrincipalIdealDomain

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- **The trace of a map preserving the range of an essentially idempotent endomorphism.** If the
square of `c` is `a • c` and `f` preserves the range of `c` (for instance because `f` commutes with
`c`, by `Function.Semiconj.mapsTo_range`), then the trace of `c * f` is `a` times the trace of `f`
on the range of `c`. The module `M` is finite free over a principal ideal domain, so the range of
`c` is finite free as well.

Over a field with `a ≠ 0` this says that `a⁻¹ • c` is a projection onto `range c`; for `a = 0` both
sides vanish, because `f * c` then squares to zero. -/
theorem LinearMap.trace_mul_eq_mul_trace_restrict_range {c f : Module.End R M} {a : R}
    (hc : c * c = a • c) (hf : ∀ x ∈ _root_.LinearMap.range c, f x ∈ _root_.LinearMap.range c) :
    _root_.LinearMap.trace R M (c * f) =
      a * _root_.LinearMap.trace R (_root_.LinearMap.range c) (f.restrict hf) := by
  -- `f * c` takes values in the range of `c`, on which it acts as `a • f`
  have hmem (x : M) : (f * c) x ∈ _root_.LinearMap.range c := hf _ ⟨x, rfl⟩
  have hres : (f * c).restrict (fun x _ ↦ hmem x) = a • f.restrict hf := by
    ext ⟨_, y, rfl⟩
    simpa [mul_apply_eq_comp] using congrArg f (LinearMap.congr_fun hc y)
  rw [_root_.LinearMap.trace_mul_comm, ← _root_.LinearMap.trace_restrict_eq_of_forall_mem _ _ hmem,
    hres, map_smul, smul_eq_mul]

/-- The principal ideal domain case of `TauCeti.LinearMap.trace_eq_mul_finrank_range`: there the
range of `f` is free, so the trace of `f` can be computed on it. The general case applies this to
the base change of `f` to the field of fractions. -/
private theorem LinearMap.trace_eq_mul_finrank_range_of_isPrincipalIdealRing {f : M →ₗ[R] M}
    {a : R} (hf : f * f = a • f) :
    _root_.LinearMap.trace R M f = a * (finrank R (_root_.LinearMap.range f) : R) := by
  have : Module.Free R (_root_.LinearMap.range f) :=
    .of_basis (Submodule.basisOfPid (Module.Free.chooseBasis R M) _).2
  have h := trace_mul_eq_mul_trace_restrict_range hf (f := 1) fun _ hx ↦ hx
  -- the identity of `M` restricts to the identity of `range f`
  have hone : (1 : Module.End R M).restrict (p := _root_.LinearMap.range f) (fun _ hx ↦ hx) = 1 :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [LinearMap.coe_restrict_apply, one_apply_eq_self, one_apply_eq_self]
  rwa [mul_one, hone, _root_.LinearMap.trace_one] at h

end PrincipalIdealDomain

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **The trace of an essentially idempotent endomorphism.** If the square of `f` is `a • f`,
then the trace of `f` is `a` times the rank of the range of `f`. The module `M` is finite free over
a domain; the range of `f` need not be free, but it becomes so over the field of fractions, and its
rank does not change there.

Over a field with `a ≠ 0` this says that `a⁻¹ • f` is a projection onto `range f`; for `a = 0`
both sides vanish, because `f` then squares to zero. -/
theorem LinearMap.trace_eq_mul_finrank_range {f : M →ₗ[R] M} {a : R} (hf : f * f = a • f) :
    _root_.LinearMap.trace R M f = a * (finrank R (_root_.LinearMap.range f) : R) := by
  -- it suffices to prove the identity in a field of fractions `K` of `R`; an abstract one, because
  -- instance search does not identify the two ring structures of `FractionRing R`
  suffices h : ∀ (K : Type _) [Field K] [Algebra R K] [IsFractionRing R K],
      algebraMap R K (_root_.LinearMap.trace R M f) =
        algebraMap R K (a * (finrank R (_root_.LinearMap.range f) : R)) from
    IsFractionRing.injective R (FractionRing R) (h (FractionRing R))
  intro K _ _ _
  have := IsLocalization.flat K (nonZeroDivisors R)
  -- the base change `g` of `f` to `K` has `g * g = a • g`
  have hg : f.baseChange K * f.baseChange K = algebraMap R K a • f.baseChange K := by
    rw [← _root_.LinearMap.baseChange_mul, hf, _root_.LinearMap.baseChange_smul, algebraMap_smul]
  -- the range of `g` is the base change of the range of `f`, which has the same rank
  have hrank : finrank K (_root_.LinearMap.range (f.baseChange K)) =
      finrank R (_root_.LinearMap.range f) := by
    rw [_root_.LinearMap.range_baseChange,
      ← (Submodule.toBaseChange.toLinearEquiv K _).finrank_eq]
    exact (TensorProduct.isBaseChange R (_root_.LinearMap.range f) K).finrank_eq
  rw [← _root_.LinearMap.trace_baseChange, trace_eq_mul_finrank_range_of_isPrincipalIdealRing hg,
    hrank, map_mul, map_natCast]

/-- **The trace of an involution and the rank of its `-1`-eigenspace**: if `σ ^ 2 = 1`, then
`2 rank ker (1 + σ) = rank M - tr σ` in `R`, an identity between ranks cast into `R`. -/
theorem LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one {σ : End R M} (hσ : σ ^ 2 = 1) :
    2 * (finrank R (_root_.LinearMap.ker (1 + σ)) : R) =
      finrank R M - _root_.LinearMap.trace R M σ := by
  -- `f = 1 + σ` has `f * f = 2 • f`, so its trace is twice its rank
  have hsq : (1 + σ) * (1 + σ) = (2 : R) • (1 + σ) := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination (norm := noncomm_ring) hσ
  have htr := trace_eq_mul_finrank_range hsq
  rw [map_add, _root_.LinearMap.trace_one] at htr
  -- rank–nullity for `f`, cast into `R`
  have hnull := congrArg (Nat.cast : ℕ → R) (1 + σ).finrank_range_add_finrank_ker
  push_cast at hnull
  linear_combination 2 * hnull + htr

end TauCeti

namespace LinearMap

open Module

section LocalRing

variable {A N : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup N] [Module A N]
  [Module.Free A N] [Module.Finite A N]

end LocalRing

end LinearMap

namespace Matrix

end Matrix
