/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Spaces/PointwiseConvergenceCLM.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Basic facts on the topology of pointwise convergence

Scalar multiplication on `E →SLₚₜ[σ] F` is jointly continuous whenever it is on `F`, since it is
computed pointwise (`PointwiseConvergenceCLM.continuousSMul`). Post-composition evaluates pointwise
as `postcomp E L f x = L (f x)` (`PointwiseConvergenceCLM.postcomp_apply_apply`), and
post-composition by the identity is the identity (`PointwiseConvergenceCLM.postcomp_id`). For a
basis `(e_j)` of a finite-dimensional codomain with coordinate functionals `(c_j)`, every map is
`∑ⱼ e_j (c_j u)` (`PointwiseConvergenceCLM.sum_postcomp_toSpanSingleton_coord`), so it is
determined by its coordinates `c_j ∘ u` (`PointwiseConvergenceCLM.ext_postcomp_coord`), and for
scalar values post-composition by `z ↦ z • c` is multiplication by `c`
(`PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul`). For
seminormed codomains, closure in the topology of pointwise convergence is characterized by
simultaneous norm approximation on finite sets of vectors
(`PointwiseConvergenceCLM.mem_closure_iff`,
`ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff_norm`). The canonical map
`ContinuousLinearMap.toPointwiseConvergenceCLM` is bijective
(`ContinuousLinearMap.toPointwiseConvergenceCLM_injective`,
`ContinuousLinearMap.toPointwiseConvergenceCLM_surjective`).
A map lies in the closure of a set of maps in this topology exactly when it is the pointwise limit
along some filter of maps eventually in the set
(`ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff`); since this topology need
not be first countable, nets or filters cannot in general be replaced by sequences here.
Closure membership yields finite-vector approximation witnesses in the set (via
`exists_mem_forall_norm_sub_apply_lt_of_toPointwiseConvergenceCLM_mem_closure_image` in
`ContinuousLinearMap`). Every closed operator-norm ball is closed in the topology of pointwise
convergence (`ContinuousLinearMap.isClosed_image_toPointwiseConvergenceCLM_closedBall`). An
intertwining relation `a ∘L v i = v i ∘L b` passes to a pointwise limit of the maps `v i`
(`ContinuousLinearMap.comp_eq_comp_of_tendsto`).
-/

public section

open Filter Topology

namespace PointwiseConvergenceCLM

/-- Evaluating `PointwiseConvergenceCLM.postcomp` on a map and a vector applies the outer map to
the value. -/
theorem postcomp_apply_apply {𝕜₁ 𝕜₂ 𝕜₃ E F G : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ]
    [AddCommGroup E] [TopologicalSpace E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [Module 𝕜₁ E] [Module 𝕜₂ F] [Module 𝕜₃ G] [ContinuousConstSMul 𝕜₂ F]
    [ContinuousConstSMul 𝕜₃ G] (L : F →SL[τ] G) (f : E →SLₚₜ[σ] F) (x : E) :
    postcomp E L f x = L (f x) :=
  DFunLike.congr_fun (postcomp_apply E L f) x

variable {𝕜₁ 𝕜₂ M E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [Monoid M] [TopologicalSpace M]
    [DistribMulAction M F] [SMulCommClass 𝕜₂ M F] [ContinuousSMul M F]

/-- **Expansion in a basis of the values.** For a basis `(e_j)` of a finite-dimensional `F` with
coordinate functionals `(c_j)`, every `u : E →Lₚₜ[𝕜] F` is the sum `∑ⱼ e_j (c_j u)` of its scalar
coordinates `c_j ∘ u` times the basis vectors. -/
theorem sum_postcomp_toSpanSingleton_coord {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι] (b : Module.Basis ι 𝕜 F)
    (u : E →Lₚₜ[𝕜] F) :
    ∑ j, postcomp E (ContinuousLinearMap.toSpanSingleton 𝕜 (b j))
      (postcomp E (b.coord j).toContinuousLinearMap u) = u := by
  ext x
  simp only [_root_.sum_apply, postcomp_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
  exact b.sum_repr (u x)

end PointwiseConvergenceCLM

namespace ContinuousLinearMap

section ClosedBall

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ] [NormedAddCommGroup E] [NormedSpace 𝕜₁ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

end ClosedBall

end ContinuousLinearMap
