/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Lp/Indicator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.One
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Indicator classes in `Lᵖ`

The class `MeasureTheory.indicatorConstLp p hs hμs c` of `s.indicator fun _ => c` is linear in the
constant `c`: Mathlib provides additivity, `MeasureTheory.indicatorConstLp_add`, and this file adds
compatibility with scalar multiplication, bundling both as the linear map
`TauCeti.indicatorConstLpₗ`. Together with the norm formula
`MeasureTheory.norm_indicatorConstLp`, this makes `c ↦ indicatorConstLp p hs hμs c` a bounded
linear map, so closed subspaces of `Lᵖ` can be tested on indicator classes of a dense set of
constants. When `μ s` is positive this map multiplies distances by `μ(s) ^ (1 / p)`, so it embeds
the constants into `Lᵖ`. Conversely, for a fixed nonzero constant, indicator classes on sets of
finite measure that are close in `Lᵖ` come from sets whose symmetric difference has small
measure; this holds for every `p ≠ 0`, including `p = ∞`.

For finite exponents, the `Lᵖ` seminorm of a fixed `Lᵖ` function on sets whose measure tends to
zero tends to zero (`MeasureTheory.MemLp.tendsto_eLpNorm_restrict_of_tendsto_measure`), so cutting
the function off to varying sets is continuous when the measures of their symmetric differences
tend to zero (`MeasureTheory.MemLp.tendsto_toLp_indicator`). The ambient measure need not be
finite.

Indicator classes of pairwise disjoint sets of finite measure span a weighted finite `ℓᵖ`
space inside `Lᵖ`, `0 < p < ∞`: the norm of
`∑ i, indicatorConstLp p (hs i) (hμs i) (c i)` is `(∑ i, μ(s i) * ‖c i‖ ^ p) ^ (1 / p)`. An
`Lᵖ` class represented by `φ ∘ G` for a simple function `G` is the sum of the indicator classes
of the fibres of `G` with constants `φ w`. For every exponent, the indicator classes of a fixed
nonzero constant on pairwise disjoint sets of finite positive measure are linearly independent, so
infinitely many such sets make `Lᵖ` infinite-dimensional.

For finite exponents, the indicator classes of the partial unions of a sequence of sets converge
to the indicator class of the union when the union has finite measure. Hence a closed additive
subgroup of `Lᵖ` containing the indicator classes of a pairwise disjoint sequence contains the
indicator class of its union. The indicator maps `c ↦ indicatorConstLp p hs hμs c` of two sets
differ in operator norm by at most `μ(s ∆ t) ^ (1 / p)`, so for finite exponents they are even
countably additive in operator norm.

In `L∞` the indicator of any measurable set is essentially bounded, whatever its measure. The
class `TauCeti.linftyIndicator μ R s hs` of `1_s` in `Lp R ∞ μ` (for any normed additive group `R`
with `1`) therefore needs no finiteness of `μ s`, unlike `indicatorConstLp`. It is additive on
disjoint sets, nonnegative when `0 ≤ (1 : R)`, vanishes on null sets (and conversely when `1 ≠ 0`),
identifies sets up to almost-everywhere equality, and equals the constant one at `univ`. For any
scalar action on `Lᵖ`, multiplying by `linftyIndicator μ 𝕜 s hs` is the indicator cutoff, both
almost everywhere and as a `MemLp.toLp` class; on constant indicator classes it intersects the
supporting sets.

## Main declarations

* `TauCeti.indicatorConstLp_eq_zero_iff`: an `Lᵖ` constant indicator class vanishes if and only if
  the set has measure zero or the constant is zero.
* `TauCeti.indicatorConstLp_congr_ae`: indicator classes of almost everywhere equal sets are equal.
* `TauCeti.memLp_indicator_const_iff`: for `0 < p < ∞`, the indicator of a set with a nonzero
  constant value is in `Lᵖ` if and only if the set has finite measure.
* `TauCeti.eNorm_indicatorConstLp`: for `0 < p < ∞`, the indicator class `c 𝟙_s` has extended
  norm `‖c‖ μ(s)^(1/p)`; `TauCeti.eNorm_indicatorConstLp_one` is the case `p = 1`.
* `TauCeti.dist_indicatorConstLp_eq_dist_mul`: on a measurable set `s` of finite positive measure,
  the indicator classes of `a` and `b` are at distance `‖a - b‖ μ(s) ^ (1 / p)`.
* `TauCeti.exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt`: indicator classes of a fixed
  nonzero constant that are close in `Lᵖ` come from sets with small symmetric difference.
* `TauCeti.indicatorConstLp_smul`: the indicator class of `a • c` is `a` times that of `c`.
* `TauCeti.indicatorConstLp_eq_smul_one`: a scalar indicator class `c 𝟙_s` is `c • 𝟙_s`.
* `TauCeti.indicatorConstLpₗ`: the indicator class `indicatorConstLp p hs hμs c` as a linear map
  in `c`.
* `TauCeti.indicatorConstLpL`: the same map `c ↦ indicatorConstLp p hs hμs c` as a continuous
  linear map.
* `ContinuousLinearMap.norm_comp_indicatorConstLpL_le`: for a continuous linear map `T` on `Lᵖ`,
  the map `c ↦ T (1_s c)` has norm at most `‖T‖ μ(s) ^ (1 / p)`.
* `TauCeti.norm_indicatorConstLpL_sub_le`: the indicator maps of two sets differ in operator norm
  by at most `μ(s ∆ t) ^ (1 / p)`.
* `TauCeti.hasSum_indicatorConstLpL`: for a finite exponent, the indicator maps of countably many
  pairwise disjoint sets sum in operator norm to the indicator map of their union.
* `MeasureTheory.MemLp.toLp_indicator_eq_indicatorConstLp`: the cut-off to `s` of a function that is
  a.e. equal to a constant `c` on `s` is the indicator class of `c`.
* `TauCeti.integral_comp_sum_indicatorConstLp`, `TauCeti.norm_sum_indicatorConstLp`,
  `TauCeti.eNorm_sum_indicatorConstLp`: the integral of `φ` along, and the `Lᵖ` norm and extended
  norm (`0 < p < ∞`) of, a sum of indicator classes of pairwise disjoint sets, with the `L¹` case
  `TauCeti.norm_sum_indicatorConstLp_one`;
  `TauCeti.norm_sum_indicatorConstLp_le` bounds the `Lᵖ` norm of such a sum.
* `TauCeti.eNorm_sum_indicatorConstLp_eq_eLpNorm`,
  `TauCeti.eLpNorm_mul_eNorm_sum_indicatorConstLp`: for every
  exponent, the extended norm of a sum of indicator classes of pairwise disjoint sets is the `Lᵖ`
  seminorm of the cell function of the norms of the constants, and the mixed seminorms of
  `Lᵖ`-valued cell functions can be taken in either order.
* `TauCeti.linearIndependent_indicatorConstLp`,
  `TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint`: indicator classes of disjoint sets of
  finite positive measure are linearly independent, and infinitely many of them make `Lᵖ`
  infinite-dimensional.
* `TauCeti.norm_toLp_smul_eq_norm_sum_indicatorConstLp`,
  `TauCeti.norm_sum_indicatorConstLp_smul_le`: rescaling the constants by `μ(s i) ^ (1 / p)`
  compares the `Lᵖ` norm of a sum of indicator classes of pairwise disjoint sets with an `ℓᵖ` norm.
* `TauCeti.tendsto_indicatorConstLp_of_monotone`: for a finite exponent, the indicator classes of
  an increasing family of measurable sets converge to the class of their union of finite measure.
* `TauCeti.indicatorConstLp_sdiff`, `TauCeti.sum_indicatorConstLp`,
  `TauCeti.hasSum_indicatorConstLp`: indicator classes are subtractive, finitely additive, and for a
  finite exponent countably additive on pairwise disjoint sets whose union has finite measure.
* `TauCeti.eq_sum_indicatorConstLp_fiber`: an `Lᵖ` class represented by `φ ∘ G`, for a simple
  function `G`, as a sum of indicator classes of the fibres of `G`.
* `TauCeti.eq_zero_of_sum_indicatorConstLp_eq_zero`: if a sum of indicator classes of pairwise
  disjoint sets vanishes in `Lᵖ`, then so does its constant on every set of positive measure.
* `TauCeti.indicatorConstLp_iUnion_mem`: for `p < ∞`, a closed additive subgroup of `Lᵖ` containing
  the indicator classes of a countable pairwise disjoint family of sets contains that of their
  union.
* `MeasureTheory.SimpleFunc.memLp_indicator`, `MeasureTheory.SimpleFunc.integrable_indicator`: a
  simple function cut off to a measurable set of finite measure lies in every `Lᵖ`.
* `TauCeti.linftyIndicator μ R s hs`: the class in `Lp R ∞ μ` of the indicator of a measurable set.
* `MeasureTheory.SimpleFunc.toLpTop_piecewise_const_zero`: the class of a simple function
  `c • 1_s` is `c • linftyIndicator μ R s hs`.
* `ContinuousLinearMap.ext_indicatorConstLp`,
  `ContinuousLinearMap.eq_zero_of_apply_indicatorConstLp`: continuous semilinear maps out of `Lᵖ`,
  `p ≠ ∞`, are determined by their values on all finite-measure constant indicator classes.
* `LinearIsometry.ext_indicatorConstLp`: the same for linear isometries out of `Lᵖ`, `p ≠ ∞`.
* `ContinuousLinearMap.compLp_indicatorConstLp`: postcomposition with a continuous linear map
  sends the indicator class of `c` to that of its image.
* `ContinuousLinearMap.eNorm_apply_indicatorConstLp_le`: a continuous linear map `T` out of `Lᵖ`
  sends `c 𝟙_s` to a vector of norm at most `‖T‖ ‖c‖ μ(s)^(1/p)`.
  `ContinuousLinearMap.eNorm_apply_indicatorConstLp_one_le` is the case of scalar `L¹` and `c = 1`.
* `ContinuousLinearMap.eq_zero_of_apply_indicatorConstLp_singleton`: a continuous linear map out of
  counting-measure `Lᵖ`, `p ≠ ∞`, that vanishes on singleton-supported vectors is zero.
* `ContinuousLinearMap.lpPairing_eq_of_apply_indicatorConstLp_eq`: a continuous linear map out of
  `Lᵖ`, `p ≠ ∞`, given on indicator classes by integration against `g ∈ L^q` through a bilinear
  map `B` is the integral pairing `B.lpPairing` with `g`.
* `LinearMap.ext_linftyIndicator`: a continuous linear map out of real `L∞` is determined by its
  values at the classes `linftyIndicator μ ℝ s hs`.
* `PositiveLinearMap.ext_linftyIndicator`: the same for positive linear functionals on real `L∞`,
  which are automatically continuous.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Zero

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

end Zero

section Distance

open scoped symmDiff

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  {s : Set α}

end Distance

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {s : Set α}

/-- A version of `Set.indicator_const_smul` for `MeasureTheory.indicatorConstLp`. -/
theorem indicatorConstLp_smul (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (a : 𝕜) (c : E) :
    indicatorConstLp p hs hμs (a • c) = a • indicatorConstLp p hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := a • c),
    Lp.coeFn_smul a (indicatorConstLp p hs hμs c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hx : x ∈ s <;> simp [hx]

variable (𝕜 p) in
/-- `MeasureTheory.indicatorConstLp` as a linear map in the constant. -/
@[expose, simps]
noncomputable def indicatorConstLpₗ (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    E →ₗ[𝕜] Lp E p μ where
  toFun := indicatorConstLp p hs hμs
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' := indicatorConstLp_smul hs hμs

section NormedField

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {s : Set α}

end NormedField

section Disjoint

variable {ι : Type*} [Fintype ι] {s : ι → Set α}

end Disjoint

section Countable

open Filter
open scoped symmDiff Topology

variable {ι : Type*} {s : ι → Set α}

end Countable

section CountableNormedField

open Filter
open scoped symmDiff Topology

variable {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {s : ι → Set α}

end CountableNormedField

section LinearIndependent

variable {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NormedField 𝕜] [NormedSpace 𝕜 E] {s : ι → Set α}

end LinearIndependent

section IndicatorContinuousOn

variable [TopologicalSpace α] [OpensMeasurableSpace α] [SecondCountableTopologyEither α E]

end IndicatorContinuousOn

end TauCeti

namespace MeasureTheory.MemLp

open Filter Set
open scoped Topology ENNReal symmDiff

end MeasureTheory.MemLp

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

section LinftyIndicator

variable {R : Type*} [NormedAddCommGroup R] [One R]

section SMul

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E]
  [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞}

end SMul

end LinftyIndicator

section LinftyIndicatorIntegral

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R]

end LinftyIndicatorIntegral

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal

end ContinuousLinearMap

namespace LinearIsometry

open MeasureTheory
open scoped ENNReal

end LinearIsometry

namespace LinearMap

open MeasureTheory TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end LinearMap

namespace PositiveLinearMap

open MeasureTheory TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end PositiveLinearMap

end
