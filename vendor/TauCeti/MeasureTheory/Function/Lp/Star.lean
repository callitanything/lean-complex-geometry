/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Lp/Star.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Algebra.Module.Star
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# The star operation on `Lp`

Mathlib equips `Lp R p μ` with the pointwise involution `star` when `R` is a normed star group.
This file records that this involution is additive, isometric and, over a star module,
conjugate-linear, and that it is composition with the conjugate-linear map `starL`
(`MeasureTheory.Lp.starL_compLp`). Thus `Lp R p μ` is a star additive monoid and a star module for
every exponent `p`, and a normed star group for `1 ≤ p`. Over `ℂ` the involution is pointwise
complex conjugation of classes of functions; these laws are part of the C⋆-algebra structure of
`L∞`. The star of an indicator class is the indicator class of the starred value
(`MeasureTheory.Lp.star_indicatorConstLp`), and likewise for a constant class
(`MeasureTheory.Lp.star_const`).
Over any `RCLike` field, a class almost everywhere equal to a real-valued function is fixed by
`star` (`MeasureTheory.Lp.star_eq_self_of_ae_eq_ofReal`), and for `1 ≤ p` pointwise real part and
scalar inclusion identify `selfAdjoint (Lp 𝕜 p μ)` `ℝ`-linearly and isometrically with `Lp ℝ p μ`
(`MeasureTheory.Lp.selfAdjointLinearIsometryEquiv`).
`star` (`MeasureTheory.Lp.star_eq_self_of_ae_eq_ofReal`).

In addition, over any seminormed ring `𝕜` with a norm-preserving additive star involution, acting
on a seminormed `𝕜`-module `E` with `‖c • x‖ = ‖c‖ * ‖x‖` (for instance a normed space over a
normed field, or a quaternionic module), pointwise scalar multiplication by `star ∘ f` preserves
`MemLp` membership whenever `u : α → E` is almost-everywhere strongly measurable, without requiring
any measurability hypothesis on `f` (`MeasureTheory.memLp_star_smul_of_memLp`,
`MeasureTheory.memLp_star_smul_iff`).
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

section StarGroup

variable {α R 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup R] [StarAddMonoid R] [NormedStarGroup R]

/-- Applying the conjugate-linear map `starL` to the values of an `Lᵖ` class is the pointwise
involution `star`. -/
@[simp]
theorem starL_compLp [NontriviallyNormedField 𝕜] [StarRing 𝕜]
    [RingHomIsometric (starRingEnd 𝕜)] [NormedSpace 𝕜 R] [StarModule 𝕜 R] (f : Lp R p μ) :
    (starL 𝕜 : R ≃L⋆[𝕜] R).toContinuousLinearMap.compLp f = star f := by
  ext
  filter_upwards [(starL 𝕜 : R ≃L⋆[𝕜] R).toContinuousLinearMap.coeFn_compLp f, coeFn_star f]
    with x h₁ h₂
  simp [h₁, h₂]

end StarGroup

section SelfAdjoint

variable {α 𝕜 : Type*} {m : MeasurableSpace α} [RCLike 𝕜]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

end SelfAdjoint

end MeasureTheory.Lp

namespace MeasureTheory

section StarSMul

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [StarAddMonoid 𝕜] [NormedStarGroup 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] {α : Type*} [MeasurableSpace α]
  {μ : Measure α}

end StarSMul

end MeasureTheory
