/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Complement.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

/-!
# Complemented submodules and continuous linear sections

Topological complementedness is preserved by continuous semilinear equivalences, allowing
continuous projections to be transported between different presentations of a module. It is also
preserved by restriction of scalars.
A continuous linear map is unchanged by the projection along its kernel onto a topological
complement of that kernel.
A continuous linear quotient map admits a continuous linear section exactly when its kernel is
continuously complemented; the section is obtained by descending the complementary projection
through the quotient. An affine combination of continuous linear right inverses is again a
right inverse (`ContinuousLinearMap.rightInverse_smul_add_smul`).
A continuous linear functional taking a nonzero value on a vector `u` splits the space as the
product of the scalars and the kernel (`TauCeti.exists_homeomorph_prod_ker`).
For a `u`-invariant submodule `p` with topological complement `q`, the restriction of `u` to `p`
is inclusion into the ambient module, followed by `u`, then projection onto `p` along `q`
(`ContinuousLinearMap.restrict_eq_projectionOntoL_comp`). More generally, a continuous linear map
preserving both summands of a topological direct sum commutes with the projection onto one summand
along the other (`Submodule.projectionL_apply_of_mapsTo`, and
`Submodule.projectionOntoL_apply_of_mapsTo` for the projection valued in the summand).
-/

public section

namespace Submodule

section Map

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M] [TopologicalSpace N]
  [Module R M] [Module S N] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ]

end Map

section RestrictScalars

variable (R : Type*) {A M : Type*} [Ring R] [Ring A] [AddCommGroup M] [TopologicalSpace M]
  [Module R M] [Module A M] [SMul R A] [IsScalarTower R A M]

end RestrictScalars

section Projection

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  {p q : Submodule R M}

end Projection

end Submodule

namespace ContinuousLinearMap

open Topology

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- A continuous linear map is unchanged by the projection along its kernel onto a topological
complement of that kernel. -/
theorem apply_projectionL_ker (f : E →L[R] F) {q : Submodule R E} (h : q.IsTopCompl f.ker)
    (x : E) : f (q.projectionL f.ker h x) = f x := by
  have hk : f (f.ker.projection q h.isCompl.symm x) = 0 :=
    LinearMap.mem_ker.mp (Submodule.projection_apply_mem _ x)
  simpa [hk] using congrArg f (Submodule.projection_add_projection_eq_self h.isCompl x)

variable [ContinuousSub E]

end ContinuousLinearMap

namespace TauCeti

section KerProd

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]

end KerProd

end TauCeti
