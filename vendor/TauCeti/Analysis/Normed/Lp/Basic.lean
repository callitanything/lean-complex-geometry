/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Lp/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Coordinates on `lp`

The characteristic equation and single-coordinate retraction identities for Mathlib's bundled
coordinate evaluation (`lp.evalCLM_apply`, `lp.evalCLM_comp_singleContinuousLinearMap`,
`lp.leftInverse_evalCLM_singleContinuousLinearMap`, `lp.evalCLM_surjective`) let users compute
with `lp.evalCLM` without unfolding its construction as a bounded linear map, and the ℓ¹ norm is
the sum of the norms of the coordinates (`lp.hasSum_norm_one`, and `lp.hasSum_enorm_one` for
extended norms), and the squared ℓ² norm is the sum of their squares (`lp.hasSum_norm_sq`); for
`1 ≤ p` the ℓ¹ norm bounds the `ℓ^p` norm (`lp.norm_le_tsum_norm`). Sequences whose coordinates
have the same norms have the same `ℓᵖ` norm (`lp.norm_eq_of_forall_norm_eq`); in particular the
sequence `i ↦ ‖f i‖` of coordinate norms of `f ∈ ℓᵖ` (`lp.normSeq`) has `ℓᵖ` norm `‖f‖`
(`lp.norm_normSeq`). For `1 ≤ p < ∞` the `p`-th power of the extended `ℓᵖ` norm is the sum of the
`p`-th powers of the extended norms of the coordinates (`lp.enorm_rpow_eq_tsum`). Coordinates pass
to limits: if `fₙ → f` in `ℓᵖ` and each `e (fₙ i)` is `A xₙ` for continuous `e`, `A` and
`xₙ → x`, then `e (f i) = A x`
(`lp.map_apply_eq_of_tendsto`). For Hölder conjugate exponents `p` and `q`, including `1` and `∞`,
every finite sum of `‖f i‖ ‖g i‖` is at most `‖f‖ ‖g‖` (`lp.sum_norm_mul_norm_le`). For `0 < p ≤ q`
the `ℓ^q` norm of a sequence is at most its `ℓᵖ` norm (`lp.norm_le_norm_of_exponent_le`), the norm
form of Mathlib's inclusion `Memℓp.of_exponent_ge`. A sequence indexed by `ℕ` whose terms are
bounded by a geometric sequence `C rⁱ` with `0 ≤ r < 1` lies in every `ℓᵖ` with `p ≠ 0`
(`Memℓp.of_norm_le_geometric`), and for `1 ≤ p` its `ℓᵖ` norm is at most `C (1 - r)⁻¹`
(`lp.norm_le_of_norm_le_geometric`). The same membership holds for a sequence indexed by `ℤ`
bounded by `C r^{|i|}` (`Memℓp.of_norm_le_geometric_natAbs`). Rescaling an infinite linearly
independent sequence, an
infinite-dimensional normed space therefore contains, for each `p ≠ 0`, a linearly independent
sequence in `ℓᵖ` (`lp.exists_linearIndependent`). Membership in `ℓᵖ` is unchanged by a unit scalar
factor (`IsUnit.memℓp_smul_iff`), and conversely, for `p ≠ 0` the geometric sequence `rⁱ`, or a
nonzero multiple `C rⁱ` of it, lies in `ℓᵖ` exactly when `‖r‖ < 1`, or `‖r‖ = 1` and `p = ∞`
(`TauCeti.memℓp_pow_iff`, `TauCeti.memℓp_const_mul_pow_iff`). The scalar coordinate vectors are
linearly independent, and vectors in the span of single-coordinate vectors vanish outside the
corresponding indices. These algebraic facts hold over normed rings at every exponent; over a ring
with the strong rank condition, for instance a field, `lp` over an infinite index type is therefore
not a finite module (`lp.not_finite`). Finite sums of single-coordinate vectors over a finset `s`
along a map `g` evaluate to the corresponding entry at `g j` (`j ∈ s`) when `g` is injective on `s`
(`lp.sum_single_apply_of_injOn_of_mem`) and vanish at coordinates not equal to any `g i` (`i ∈ s`)
(`lp.sum_single_apply_eq_zero_of_forall_ne`), so their support is contained in `g '' s`
(`lp.support_sum_single_subset`), and the `p`-th power of their extended norm is the sum of the
`p`-th powers of the extended norms of the entries for `1 ≤ p < ∞`
(`lp.enorm_sum_single_of_injOn`). For distinct indices `i ≠ j`, the norm of a difference of two
single-coordinate vectors equals `(‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)` for `0 < p < ∞`
(`lp.norm_single_sub_single_of_ne`), and the distance between them equals
`(‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)` for `1 ≤ p < ∞` (`lp.dist_single_single_of_ne`), so distinct unit
coordinate vectors in `ℓ²` sit at pairwise distance `√2` (`lp.dist_single_one_eq_sqrt_two`).
Subtracting a finite sum of coordinate vectors
zeroes out those coordinates (`lp.sub_sum_single_apply`) and does not increase the `ℓᵖ` norm, for
any `p` (`lp.norm_sub_sum_single_le`); in `ℓ∞`, a family vanishing at infinity is the sum of
its coordinate vectors (`lp.hasSum_single_of_tendsto_cofinite`). For `1 ≤ p < ∞`,
`lp.hasSum_single` gives density of finitely supported families (`lp.dense_setOf_finite_support`).
Coordinate vectors commute with
`star` (`lp.single_star`) and, in `ℓ∞`, with multiplication (`lp.single_mul`). In `ℓ²`, the
squared norm of a finite sum of single-coordinate vectors is the sum of the squared norms of its
coordinates
(`lp.norm_sum_single_sq`, and `lp.enorm_sum_single` for the extended norm). It follows that the
operators `v ↦ (aᵢ v)ᵢ` from `F` to `ℓ²(F)` and `(wᵢ) ↦ ∑ᵢ aᵢ wᵢ` from `ℓ²(F)` to `F`, for finitely
many scalars `aᵢ`, have norm at most `‖(aᵢ)‖_{ℓ²}` (`lp.norm_sum_single_comp_lsmul_le`,
`lp.norm_sum_lsmul_comp_evalCLM_le`).

A uniformly bounded family of operators with a common domain assembles into an `ℓ∞`-valued
operator (`ContinuousLinearMap.piLpInfty`), with the same norm bound.

For `p ≠ ∞`, every sequence in `ℓᵖ` has countable support (`Memℓp.countable_dsupport`,
`lp.countable_dsupport`). For `1 ≤ p ≤ ∞`, if `lp E p` is separable then every fibre `E i` is
separable (`lp.separableSpace_apply_of_separableSpace`) and `{i | Nontrivial (E i)}` is countable
because the open balls of radius `‖v i‖ / 2` around `lp.single p i (v i)` (`v i ≠ 0`) are pairwise
disjoint (`lp.countable_nontrivial_of_separableSpace`, `lp.countable_of_separableSpace`,
`lp.not_separableSpace_of_not_countable`); for instance `lp E p` over `[a, b]` (`a < b`) with
nontrivial fibres is nonseparable (`lp.not_separableSpace_Icc`). Conversely, for `1 ≤ p < ∞`,
separable fibres and countably many nontrivial fibres suffice for separability
(`lp.separableSpace_of_countable_nontrivial`, `lp.separableSpace`), yielding the full
characterization `lp.separableSpace_iff` (and `lp.separableSpace_iff_countable` when every fibre is
nontrivial and separable).

The single-coordinate embedding `lp.single p i` is injective at every exponent
(`lp.single_injective`), so `lp E p` is nontrivial whenever at least one summand is
(`lp.nontrivial_at`, `lp.nontrivial_iff`, `lp.instNontrivial`, `lp.instNontrivialOfNonempty`).

For `p ≠ ∞` the coordinate vectors span a dense subspace, so a uniformly bounded family of
operators on `lp E p` that converges on every `single i x` converges at every vector
(`lp.tendsto_apply_of_tendsto_apply_single`). For `q ≠ ∞`, a continuous linear map `T` out of
scalar `ℓ^q` is given by its coordinate series `T x = ∑ i, xᵢ • T eᵢ`
(`ContinuousLinearMap.hasSum_smul_lp_single`), so an operator out of `ℓ^q` into a Hausdorff space is
determined by its values on the unit coordinate vectors (`ContinuousLinearMap.ext_lp_of_ne_top`).
On ℓ¹, a uniform bound `C` on the norms `‖T eᵢ‖` bounds `‖T‖`
(`ContinuousLinearMap.opNorm_lpOne_le`), so the norm of `T` is the supremum of the norms `‖T eᵢ‖`
(`ContinuousLinearMap.norm_eq_ciSup_norm_lp_single`,
`ContinuousLinearMap.nnnorm_eq_ciSup_nnnorm_lp_single`). For iterated `ℓᵖ` spaces (`1 ≤ p`), the
uncurried sequence lies in `ℓᵖ` on the product index type (`lp.memℓp_prod`), and for `1 ≤ p < ∞`
the `p`-th powers of the doubly indexed coordinate norms are summable
(`lp.summable_norm_rpow_prod`).

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapter 1.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., §I.4.
-/

public section

open scoped ENNReal NNReal lp Topology
open Filter

namespace ContinuousLinearMap

variable {ι 𝕜 X : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

end ContinuousLinearMap

namespace lp

variable {ι 𝕜 : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
  {p : ℝ≥0∞}

section Single

variable [DecidableEq ι]

end Single

section Operator

open ContinuousLinearMap

variable {𝕜 R F : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module R F] [IsBoundedSMul R F]
  [IsScalarTower 𝕜 R F] [DecidableEq ι]

end Operator

section Density

variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Density

section Nontrivial

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

end Nontrivial

section Separability

end Separability

end lp

section Smul

variable {ι 𝕜 : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [NormedRing 𝕜]
  [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]

end Smul

section Geometric

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} {C r : ℝ}

/-- A sequence whose terms are bounded by a geometric sequence `C rⁱ` with `0 ≤ r < 1` lies in
every `ℓᵖ` with `p ≠ 0`. -/
theorem Memℓp.of_norm_le_geometric {f : ∀ i, E i} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ i, ‖f i‖ ≤ C * r ^ i) (hp : p ≠ 0) : Memℓp f p := by
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hf 0).trans_eq (by simp))
  have hgeom (t : ℝ≥0∞) (ht : 0 < t.toReal) : Memℓp f t := by
    refine memℓp_gen <| Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one hr0 hr1 ht)).mul_left (C ^ t.toReal))
    calc ‖f i‖ ^ t.toReal ≤ (C * r ^ i) ^ t.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (hf i) ht.le
      _ = C ^ t.toReal * (r ^ t.toReal) ^ i := by
          rw [Real.mul_rpow hC (by positivity), Real.rpow_pow_comm hr0]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (hgeom 1 (by simp)).of_exponent_ge le_top
  · exact hgeom p (ENNReal.toReal_pos hp hptop)

namespace TauCeti

end TauCeti

end Geometric

namespace ContinuousLinearMap

section Coordinates

variable {𝕜 ι E : Type*} [DecidableEq ι] {q : ℝ≥0∞} [Fact (1 ≤ q)]

section NormedRing

variable [NormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

end NormedRing

variable [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end Coordinates

end ContinuousLinearMap
