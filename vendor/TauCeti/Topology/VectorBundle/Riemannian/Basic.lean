/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Riemannian/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Continuity and compactness in Riemannian vector bundles

In a vector bundle whose fibers carry inner products depending continuously on the base point,
the fiber norm is a continuous function on the total space.  When the model fiber is
finite-dimensional, this file proves that the vectors of norm at most `r` lying over a compact
subset of the base form a compact subset of the total space.  The compactness statement holds more
generally for fiber norms that are continuous on the total space and for which each
trivialization is locally bounded, as for the operator norm on covectors. Similarly, the pointwise
inner product of two continuous sections for a `Bundle.ContinuousRiemannianMetric`, which need not
be registered as a `RiemannianBundle` instance, is continuous.

This is the properness statement that turns a bound on the speed of a curve in the base together
with relative compactness of its image into relative compactness of its velocity lift.  The
part of the bundle lying over a compact set need not be compact on its own: the fibers of a
bundle with a positive-dimensional model fiber are noncompact, so the norm bound is what makes
the statement true.  The proof is local: near each point of the base, the fiber norm bounds the
model norm of the coordinates in the trivialization at that point (in the Riemannian case by
`eventually_norm_trivializationAt_lt`), so the coordinates of a convergent ultrafilter of bounded
vectors converge too.

Pulling a continuous metric back along a continuously evaluated family of linear maps gives a
continuous family of bilinear forms on a fixed finite-dimensional model. This does not require
continuous reference inner products on the fibres.

## Main results

* `TauCeti.inner_eq_of_totalSpaceMk_eq`: equal points in a bundle total space with fibrewise inner
  products have equal fibre inner products.
* `Continuous.norm_bundle`: the fiber norm of a continuous map into the fibers of a continuous
  Riemannian bundle is continuous, with `TauCeti.continuous_norm_bundle` its tautological case.
* `Bundle.Trivialization.continuousAt_norm_symmL`: in a continuous Riemannian bundle, the fiber
  norm of `e.symmL ℝ (b x) (w x)` is continuous at `x₀` when `b` and `w` are continuous at `x₀`
  and `b x₀ ∈ e.baseSet`.
* `Bundle.Trivialization.continuousOn_innerSL_comp_symmL`: the covectors `⟪η x, ·⟫` of a
  section continuous on a subset of the base set of a trivialization, read in it, are continuous
  there, with `Bundle.Trivialization.continuousAt_innerSL_comp_symmL` its version at a point.
* `IsOpen.norm_lt_bundle`: the vectors of norm less than `r` over an open set form an open subset
  of the total space.
* `IsCompact.norm_le_bundle`: the vectors of norm at most `r` over a compact set form a compact
  subset of the total space.
* `IsCompact.norm_le_bundle_of_continuous`: the same for a continuous fiber norm with locally
  bounded trivializations.
* `Bundle.RiemannianMetric.ext`: bare Riemannian metrics are equal when their fibrewise inner
  products agree.
* `Bundle.RiemannianBundle.ext`: two `RiemannianBundle` structures are equal when their
  fibrewise inner products agree.
* `Bundle.RiemannianMetric.inner_riemannianBundle`: the inner product induced by
  `[RiemannianBundle]` is `RiemannianBundle.g.inner`.
* `Bundle.RiemannianMetric.norm_eq_sqrt_inner`: the induced fiber norm equals the
  square root of the diagonal inner product.
* `Bundle.RiemannianMetric.isSymm_toBilinForm_inner`: the inner product of a Riemannian metric
  on a fiber is a symmetric bilinear form.
* `Bundle.RiemannianMetric.inner_self_nonneg`: the diagonal values `g(v, v)` of a metric are
  nonnegative.
* `Bundle.ContinuousRiemannianMetric.ext`: continuous Riemannian metrics are equal when their
  fibrewise inner products agree.
* `Bundle.RiemannianMetric.toContinuousRiemannianMetric`: a Riemannian metric whose induced fibre
  inner products vary continuously, as a continuous Riemannian metric.
* `Bundle.ContinuousRiemannianMetric.continuous_inner`: the pointwise inner product of two
  continuous maps into the fibers is continuous, with versions `continuousWithinAt_inner`,
  `continuousAt_inner` and `continuousOn_inner`.
* `Bundle.ContinuousRiemannianMetric.hasCompactSupport_inner`: the scalar pairing is compactly
  supported when either section is compactly supported.
-/

public section

open Bundle Filter Set
open scoped Topology

namespace TauCeti

end TauCeti

variable
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

section Norm

variable [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

variable {X : Type*} [TopologicalSpace X] {b : X → B} {v : ∀ x, E (b x)}

/-- Given a continuous map into the fibers of a continuous Riemannian bundle, its fiber norm is
a continuous function. -/
theorem Continuous.norm_bundle (hv : Continuous fun x ↦ (v x : TotalSpace F E)) :
    Continuous fun x ↦ ‖v x‖ := by
  simp only [norm_eq_sqrt_real_inner]
  exact (hv.inner_bundle hv).sqrt

namespace TauCeti

variable (F E) in
/-- In a continuous Riemannian bundle, the fiber norm is a continuous function on the total
space. -/
theorem continuous_norm_bundle : Continuous fun z : TotalSpace F E ↦ ‖z.snd‖ :=
  Continuous.norm_bundle (b := TotalSpace.proj) (v := fun z ↦ z.snd)
    (continuous_id.congr fun z ↦ (TotalSpace.eta z).symm)

end TauCeti

/-- **Pairing with a section continuous at a point, in a trivialization.** For a section `η` of a
continuous Riemannian bundle with finite-dimensional model fiber, continuous at a point `x₀` of the
base set of a trivialization `e`, the covectors `⟪η x, ·⟫` read in `e`,
`x ↦ ⟪η x, ·⟫ ∘L e.symmL ℝ x`, are continuous at `x₀`. -/
theorem Bundle.Trivialization.continuousAt_innerSL_comp_symmL [FiniteDimensional ℝ F]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {η : ∀ x, E x} {x₀ : B}
    (hx₀ : x₀ ∈ e.baseSet) (hη : ContinuousAt (fun x ↦ TotalSpace.mk' F x (η x)) x₀) :
    ContinuousAt (fun x ↦ innerSL ℝ (η x) ∘L e.symmL ℝ x) x₀ := by
  have hx : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds hx₀
  refine continuousAt_clm_apply.2 fun v ↦ ?_
  -- The section `x ↦ e.symm x v` is continuous at `x₀`.
  have hv : ContinuousAt (fun x ↦ TotalSpace.mk' F x (e.symm x v)) x₀ :=
    (e.continuousOn_symm.continuousAt (prod_mem_nhds hx univ_mem)).comp
      (f := fun x ↦ (x, v)) (by fun_prop)
  refine (hη.inner_bundle hv).congr ?_
  filter_upwards [hx] with x hx
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, e.symmL_apply hx]

end Norm

section Compact

variable [FiniteDimensional ℝ F]

section General

variable [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

end General

variable [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

end Compact

namespace Bundle.RiemannianMetric

variable {B : Type*} {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)]

end Bundle.RiemannianMetric

namespace Bundle.RiemannianBundle

variable {B : Type*} {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)]

end Bundle.RiemannianBundle

namespace Bundle.ContinuousRiemannianMetric

section Inner

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type*} [TopologicalSpace X] {b : X → B} {v w : ∀ x, E (b x)} {s : Set X} {x₀ : X}

end Inner

section BilinearComp

variable [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

end BilinearComp

end Bundle.ContinuousRiemannianMetric

namespace Bundle.RiemannianMetric

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousConstSMul ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

end Bundle.RiemannianMetric
