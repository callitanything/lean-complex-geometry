/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Resolvent/LowerBound.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.SmulSub
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Resolvents from lower bounds

A surjective shift of a partial linear map that is bounded below has a bounded two-sided
inverse. The inverse bound does not require completeness or closedness of the operator.
This criterion turns domainwise estimates into resolvent existence and operator-norm bounds,
in particular for nonreal shifts of self-adjoint operators. Conversely, a resolvent bound
`‖R‖ ≤ c⁻¹` is the same as the lower bound `c * ‖x‖ ≤ ‖z • x - A x‖` on the domain, and every
resolvent satisfies `‖x‖ ≤ ‖R‖ * ‖z • x - A x‖`. In particular approximate eigenvectors of `A`
for `mu` force `‖z - mu‖⁻¹ ≤ ‖R‖`
(`LinearPMap.IsResolventAt.inv_norm_sub_le_norm_of_tendsto`).

The norm estimates hold on seminormed spaces. The inverse-existence criterion only needs a
normed additive group with a module structure over a commutative ring; it requires no norm on
the scalars or continuity of their action.
-/

public section

namespace LinearPMap

section Seminormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E} {z : 𝕜} {c : ℝ}

end Seminormed

section Normed

variable {𝕜 E : Type*} [CommRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  {A : E →ₗ.[𝕜] E} {z : 𝕜} {c : ℝ}

/-- A surjective shift bounded below by a positive constant has a bounded two-sided inverse. -/
theorem mem_continuousResolventSet_of_surjective_of_norm_le
    (hsurj : Function.Surjective fun x : A.domain => z • (x : E) - A x)
    (hc : 0 < c) (hbound : ∀ x : A.domain, c * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖) :
    z ∈ A.continuousResolventSet := by
  obtain ⟨J, hJ, hright, hleft⟩ :=
    exists_linearMap_inverse_smul_sub ⟨smul_sub_injective_of_norm_le hc hbound, hsurj⟩
  have hnorm (y : E) : ‖J y‖ ≤ c⁻¹ * ‖y‖ := by
    rw [le_inv_mul_iff₀ hc]
    simpa only [hright] using hbound ⟨J y, hJ y⟩
  refine IsResolventAt.mem_continuousResolventSet (R := J.mkContinuous c⁻¹ hnorm)
    (isResolventAt_iff_surjective_and_apply_smul_sub.mpr ⟨hsurj, fun x => ?_⟩)
  rw [LinearMap.mkContinuous_apply, hleft]

end Normed

end LinearPMap
