/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/LinearPMap/Resolvent.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Resolvents of self-adjoint partial linear maps

A scalar `z` at which the shift `x ↦ z • x - A x` of a self-adjoint partial linear map is
bounded below by `c‖x‖`, with `c > 0`, is a resolvent point, and `‖R(z)‖ ≤ c⁻¹`; at a real `z`
this is the quantitative form of `z ∉ σ(A)`; in particular, a real number strictly below a lower
bound `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` is a resolvent point. Every nonreal scalar `z` is such a point with
`c = |im z|`, which gives the sharp upper bound `‖R(z)‖ ≤ |im z|⁻¹`. The spectrum is therefore
real. Taking the adjoint of a resolvent conjugates its scalar parameter; in particular, resolvents
at real points are self-adjoint. These facts provide the bounded inverses used in Cayley
transforms and imaginary-shift approximations of unbounded self-adjoint operators.

The off-real estimates and surjectivity come from
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`; the bounded inverse uses
`LinearPMap.mem_continuousResolventSet_of_surjective_of_norm_le`. The scalar field may be any
`RCLike` field, with no finite-dimensionality assumption.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Chapter VIII.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Chapter 5.
-/

public section

namespace TauCeti

open _root_.LinearPMap
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A B : E →ₗ.[𝕜] E} {z : 𝕜}

variable [CompleteSpace E]

/-- **Resolvent from a lower bound.** If the shift `x ↦ z • x - A x` of a self-adjoint partial
linear map dominates `c * ‖x‖` on the domain for some `c > 0`, then `z` is a resolvent point. -/
theorem _root_.IsSelfAdjoint.mem_continuousResolventSet_of_norm_le (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hbound : ∀ x : A.domain, c * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖) :
    z ∈ A.continuousResolventSet :=
  mem_continuousResolventSet_of_surjective_of_norm_le
    (hA.smul_sub_surjective_of_norm_le hc hbound) hc hbound

/-- **A real number below a lower bound is a resolvent point.** If a self-adjoint partial linear
map `A` satisfies `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on its domain and `t < γ`, then `t` lies in the
resolvent set of `A`. -/
theorem _root_.IsSelfAdjoint.ofReal_mem_continuousResolventSet_of_lt (hA : IsSelfAdjoint A)
    {γ t : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜) (ht : t < γ) :
    (t : 𝕜) ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_norm_le (sub_pos.2 ht) (sub_mul_norm_le_norm_smul_sub hγ t)

section Complex

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

end Complex

end TauCeti
