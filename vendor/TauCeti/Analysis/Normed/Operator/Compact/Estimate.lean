/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Compact/Estimate.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# Peetre's compact-error estimate

An estimate `‖x‖ ≤ C * ‖T x‖ + ‖K x‖`, with `K` compact, forces the kernel of `T` to be
finite dimensional.
The compact operator may be replaced by any map `f`, not necessarily linear, sending the closed unit
ball into a compact set with `‖x - y‖ ≤ C * dist (f x) (f y)` on the ball
(`FiniteDimensional.of_norm_sub_le_mul_dist`); this is how a space of functionals represented by
chosen, compactly bounded fields is shown to be finite-dimensional. Likewise a vector space with
no topology is finite-dimensional if an injective linear map `L` into a normed space sends every
`x` with `‖L x‖ < c`, for some `c > 0`, into a totally bounded set
(`FiniteDimensional.of_injective_of_totallyBounded`).
If the domain is complete, the estimate also makes `T` bounded below on any closed subspace
disjoint from its kernel, and the range of `T` is closed over any
nontrivially normed field. The closed-range step needs no complement of the kernel: by the
sequential criterion `ContinuousLinearMap.isClosed_range_of_exists_subseq_tendsto` from
`TauCeti.Analysis.Normed.Operator.ClosedRange`, an operator has closed range as soon as every
bounded sequence with convergent images has a convergent subsequence.

This is the functional-analytic step that turns an elliptic estimate with a compact interior
error into finite-dimensional kernel and closed range. It does not assert finite-dimensional
cokernel: that requires a corresponding estimate for the adjoint or another argument.

The sequential form says that a bounded sequence whose `T`-images converge has a convergent
subsequence. Its limit solves the limiting equation. No completeness of either target space
is needed; the compact-error target may even be seminormed.

On a complete domain the estimate also bounds the distance to the kernel: the quotient norm of
`x` modulo `ker T` is at most `C' * ‖T x‖`, over any nontrivially normed field. Over `ℝ` or `ℂ`
(more generally, a field with `IsRCLikeNormedField`) the finite-dimensional kernel moreover has a
closed complement, and the bound is witnessed by a continuous projection `P` onto `ker T` with
`‖x - P x‖ ≤ C' * ‖T x‖`. This is the abstract form of the Deny–Lions lemma: applied to the highest
weak derivative of a Sobolev space with compact lower-order inclusion, it says that the quotient
norm modulo the kernel of the top derivative is equivalent to the top seminorm.

An estimate `‖x‖ ≤ C * (‖T x‖ + ‖K x‖)`, the usual shape of an elliptic estimate, has this form
after rescaling `K` (`ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm`).

Two consequences adapt such an estimate to a changed operator or a changed error term. A compact
perturbation `S` of `T` satisfies an estimate of the same form
(`ContinuousLinearMap.exists_compact_estimate_of_isCompactOperator_sub`), so the semi-Fredholm
conclusions pass to `S`. And on a complete domain, over any nontrivially normed field, the compact
error may be replaced by `‖j x‖` for any continuous linear `j` which is injective on `ker T`,
compact or not (`ContinuousLinearMap.exists_norm_le_mul_norm_add_norm_of_compact_estimate`): the
pair `(T, j)` is injective and satisfies the same compact-error estimate, so it is bounded below.
For an elliptic operator with a compact lower-order perturbation, this recovers the elliptic
estimate with an `Lᵖ` error term from one whose error contains the perturbation.

The argument uses Mathlib's Riesz lemma, uniform-inducing maps, the sequential closed-range
criterion and quotient estimate, and the compact-operator subsequence API in
`TauCeti.Analysis.Normed.Operator.Compact.Basic`.
The normalization argument extends the one for `1 - K` in
`IsCompactOperator.exists_pos_mul_norm_le_of_disjoint_ker` to operators with distinct targets
for the principal term and the compact error.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Appendix A.1: estimates with a compact error in the Fredholm criterion.
* J. Peetre, *Another approach to elliptic boundary problems*, Comm. Pure Appl. Math. 14 (1961),
  711–731.
* L. Tartar, *An Introduction to Sobolev Spaces and Interpolation Spaces*, Springer (2007):
  the Peetre–Tartar lemma, the quotient estimate modulo the kernel.
-/

public section

namespace ContinuousLinearMap

open Filter
open scoped Topology

section Seminormed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
variable [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {C : ℝ}

end Seminormed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
variable {C : ℝ}

/-- An operator satisfying an a priori estimate with a compact error has finite-dimensional
kernel. The domain and the target spaces need not be complete, and the target spaces need
only be seminormed. -/
theorem finiteDimensional_ker_of_compact_estimate [CompleteSpace 𝕜]
    [SeminormedAddCommGroup F] [Module 𝕜 F] (T : E →L[𝕜] F) {K : E →L[𝕜] G}
    (hK : IsCompactOperator K) (hbound : ∀ x, ‖x‖ ≤ C * ‖T x‖ + ‖K x‖) :
    FiniteDimensional 𝕜 T.ker := by
  by_contra hfinite
  obtain ⟨R, v, _, hvbound, hvsep⟩ := exists_seq_norm_le_one_le_norm_sub hfinite
  have hKker : IsCompactOperator (K.comp T.ker.subtypeL : T.ker →ₗ[𝕜] G) := by
    simpa only [coe_coe, coe_comp] using hK.comp_clm T.ker.subtypeL
  obtain ⟨m, n, hmn, hclose⟩ := hKker.exists_dist_lt_of_norm_le hvbound zero_lt_one
  have h := hbound ((v m : E) - (v n : E))
  have hTv (i : ℕ) : T (v i : E) = 0 := (v i).property
  simp only [map_sub, hTv, sub_self, norm_zero, mul_zero, zero_add] at h
  have hsep : 1 ≤ ‖(v m : E) - (v n : E)‖ := hvsep hmn.ne
  exact (hsep.trans h).not_gt (by simpa [dist_eq_norm] using hclose)

section CompleteDomain

variable [CompleteSpace E]

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) {K : E →L[𝕜] G}

section Projection

variable [IsRCLikeNormedField 𝕜]

end Projection

end CompleteDomain

end ContinuousLinearMap
