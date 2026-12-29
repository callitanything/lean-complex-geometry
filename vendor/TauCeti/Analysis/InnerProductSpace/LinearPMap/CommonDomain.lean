/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/LinearPMap/CommonDomain.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

/-!
# Self-adjoint operators on a common domain

Let `H` be an inner product space and `ι, A : D →L H` bounded operators with `ι` injective, so
that `LinearMap.domainOperator ι A hι` of the underlying linear maps is the unbounded operator on
`H` with domain `range ι` acting by `ι x ↦ A x`. This file translates the symmetry and
self-adjointness of that operator into conditions on the pair `(ι, A)`.

* It is symmetric exactly when `⟪A x, ι y⟫ = ⟪ι x, A y⟫` for all `x, y : D`
  (`LinearMap.isFormalAdjoint_domainOperator_iff`), the symmetry hypothesis of the
  common-domain trajectory operators `TauCeti.WeakDerivStep.domainTrajectoryOperator`. Then
  solutions of `A x = c • ι x` for distinct real `c` have orthogonal images under `ι`
  (`ContinuousLinearMap.inner_eq_zero_of_apply_eq_smul`).
* On a Hilbert space, a symmetric pair for which `c • ι - A` is surjective at one real `c`, for
  instance a pair with `A` invertible, gives a self-adjoint operator
  (`ContinuousLinearMap.isSelfAdjoint_domainOperator`,
  `ContinuousLinearMap.isSelfAdjoint_domainOperator_of_isInvertible`).
* Conversely, for a self-adjoint operator and complete `D`, every nonreal shift `c • ι - A` is
  invertible (`ContinuousLinearMap.isInvertible_smul_sub_of_isSelfAdjoint_domainOperator`).

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, Section 4 (paths of self-adjoint operators on a fixed domain `W ⊂ H`).
-/

public section

noncomputable section

open Function

namespace LinearMap

variable {𝕜 D D' H K : Type*} [RCLike 𝕜] [AddCommMonoid D] [Module 𝕜 D]
  [AddCommMonoid D'] [Module 𝕜 D'] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  {ι : D →ₗ[𝕜] H} {A : D →ₗ[𝕜] K} {ι' : D' →ₗ[𝕜] K} {B : D' →ₗ[𝕜] H}
  {hι : Injective ι} {hι' : Injective ι'}

/-- Operators on injectively embedded domains are formally adjoint exactly when their values
satisfy the inner product identity on the original domains. -/
theorem isFormalAdjoint_domainOperator_iff :
    (ι.domainOperator A hι).IsFormalAdjoint (ι'.domainOperator B hι') ↔
      ∀ x y, inner 𝕜 (A x) (ι' y) = inner 𝕜 (ι x) (B y) := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · simpa only [domainOperator_apply_mk] using
      h ⟨ι x, apply_mem_domain_domainOperator _ _ hι x⟩
        ⟨ι' y, apply_mem_domain_domainOperator _ _ hι' y⟩
  · rintro ⟨_, hx⟩ ⟨_, hy⟩
    obtain ⟨x, rfl⟩ := (mem_domain_domainOperator_iff _ _ hι).1 hx
    obtain ⟨y, rfl⟩ := (mem_domain_domainOperator_iff _ _ hι').1 hy
    simpa only [domainOperator_apply_mk] using h x y

end LinearMap

namespace ContinuousLinearMap

section InnerProduct

variable {𝕜 D H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Topological

variable [AddCommGroup D] [Module 𝕜 D] [TopologicalSpace D] {ι A : D →L[𝕜] H} {hι : Injective ι}

end Topological

section Normed

variable [NormedAddCommGroup D] [NormedSpace 𝕜 D] {ι A : D →L[𝕜] H} {hι : Injective ι}

end Normed

end InnerProduct

end ContinuousLinearMap
