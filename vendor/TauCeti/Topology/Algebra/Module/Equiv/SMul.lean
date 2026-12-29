/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Equiv/SMul.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Rescaling continuous linear equivalences

A continuous linear equivalence `T : E ≃L[𝕜] F` over a semifield can be multiplied by a nonzero
scalar `d`; the result is again a continuous linear equivalence, whose inverse is `d⁻¹ • T⁻¹`.
The construction uses Mathlib's `ContinuousLinearEquiv.ofContinuousLinearMap`.

Dually, multiplying a continuous linear map by a nonzero scalar `c` is composing it with the
scalar equivalence `ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)`, so results about
composition with equivalences apply to scalar multiples. As a continuous linear map, the scalar
equivalence of a group element `g` is `g • id`, and its inverse is `g⁻¹ • id`
(`ContinuousLinearEquiv.coe_smulLeft`, `ContinuousLinearEquiv.coe_smulLeft_symm`), for any group
acting as `smulLeft` requires; pointwise, the inverse acts as `g⁻¹`
(`ContinuousLinearEquiv.smulLeft_symm_apply`).

For the plain linear equivalence `LinearEquiv.smulOfUnit a` of a unit `a` of a topological ring
acting continuously on `M`, the inverse evaluated at a fixed vector depends continuously on `a`
in the topology of the units (`LinearEquiv.continuous_smulOfUnit_symm_apply`).
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [Semifield 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 E]
  [ContinuousConstSMul 𝕜 F]

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {𝕜 M M₂ : Type*} [Semifield 𝕜]
  [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module 𝕜 M₂] [ContinuousConstSMul 𝕜 M₂]

/-- Multiplying by a nonzero scalar is composing with the corresponding scalar equivalence. -/
theorem smul_eq_smulLeft_comp {c : 𝕜} (hc : c ≠ 0) (f : M →L[𝕜] M₂) :
    c • f = (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : M₂ ≃L[𝕜] M₂) ∘L f := by
  ext; simp

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {R M G : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [Group G] [DistribMulAction G M] [ContinuousConstSMul G M] [SMulCommClass G R M]

end ContinuousLinearEquiv

namespace LinearEquiv

variable {R M : Type*} [CommSemiring R] [TopologicalSpace R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [ContinuousSMul R M]

end LinearEquiv
