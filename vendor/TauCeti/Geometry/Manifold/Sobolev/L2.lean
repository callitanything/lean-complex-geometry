/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Sobolev/L2.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra

/-!
# The Sobolev space `H⁰(M)` of a compact manifold is `L²(M, μ)`

Let `M` be a compact manifold modelled on `ℝⁿ` and `ψᵢ` finitely many cutoffs in charts `eᵢ`
whose readings `Ψᵢ = ψᵢ ∘ eᵢ` on `M` add up to `1`. The Sobolev space `H^s(M)` of this chart
partition (`TauCeti.chartSobolevSpace`) is the completion of the smooth functions in the norm
`(∑ᵢ ‖ψᵢ · (u ∘ eᵢ⁻¹)‖²_{H^s})^{1/2}`. Let `μ` be a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume. This file shows that at
order `s = 0` the chart norm and the `L²(μ)` norm are equivalent on smooth functions:

`c ‖u‖_{L²(μ)} ≤ (∑ᵢ ‖ψᵢ · (u ∘ eᵢ⁻¹)‖²_{L²})^{1/2} ≤ C ‖u‖_{L²(μ)}`

(`TauCeti.exists_norm_chartReading_zero_le_norm_toLp` and
`TauCeti.exists_norm_toLp_le_norm_chartReading_zero`).
Since the smooth functions are dense in both spaces (`ContMDiffMap.denseRange_toL2`), the identity
of smooth functions extends to an isomorphism of Banach spaces `H⁰(M) ≃ L²(M, μ)`
(`TauCeti.chartSobolevSpaceZeroEquivLp`). It is not an isometry: the chart norm depends on the
partition, while the `L²(μ)` norm depends on `μ`.

The `L²(μ)` inner product `∫ ⟪u, v⟫ dμ` is the one in which formal adjoints are taken, so this
isomorphism lets the formal adjoint of an operator on smooth functions act on the Hilbert space
`H⁰(M)` of the chart partition, as needed to describe the cokernel of an elliptic operator.
For `s ≥ 0` the space `H^s(M)` is a subspace of `L²(M, μ)` (`TauCeti.chartSobolevToLp`, injective
by `TauCeti.chartSobolevToLp_injective`). These subspaces decrease as `s` grows
(`TauCeti.range_chartSobolevToLp_subset`), and the classes of smooth functions are exactly the
elements of all of them (`TauCeti.exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp`). If `Q` is
a formal adjoint of `P` for `μ`, then any extensions of `P` and `Q` to the Sobolev scale are
adjoint for the `L²` inner product
(`TauCeti.inner_chartSobolevToLp_eq_of_forall_integral_inner_eq`).

The bounds are local, and hold in every `Lᵖ` (`TauCeti.exists_eLpNorm_cutoffPushforwardSchwartz_le`,
`TauCeti.exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le`). In a chart `e` where `μ` is `ρ(y) dy`,
the density `ρ` is bounded above and below by positive constants on the compact support `K` of the
cutoff `ψ`, so `dy` and `ρ dy` dominate each other on `K`. For the upper bound, the reading
`ψ · (u ∘ e⁻¹)` is supported in `K`, where its `Lᵖ(dy)` norm is controlled by its `Lᵖ(ρ dy)` norm,
which is the `Lᵖ(μ)` norm of `(ψ ∘ e) u`, at most `sup |ψ|` times that of `u`. The same argument
bounds every continuous function on `ℝⁿ` supported in `K` and dominated on the chart source by a
function on `M` (`TauCeti.exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le`).
For the lower bound, `u = ∑ᵢ Ψᵢ u`, and the `Lᵖ(μ)` norm of `Ψᵢ u` is the `Lᵖ(ρ dy)` norm of the
reading `ψᵢ · (u ∘ eᵢ⁻¹)`, supported in `K`, where it is controlled by its `Lᵖ(dy)` norm.

## Main results

* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le`: a continuous function on a compact
  subset of a chart target, dominated on the chart source by a function `g` on `M`, is bounded in
  `Lᵖ` by `g`.
* `TauCeti.exists_eLpNorm_cutoffPushforwardSchwartz_le`,
  `TauCeti.exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le`: reading a function in a chart through
  a cutoff is bounded in `Lᵖ`, in both directions.
* `TauCeti.exists_norm_chartReading_zero_le_norm_toLp`: the chart norm of order `0` is bounded by
  the `L²(μ)` norm.
* `TauCeti.exists_norm_toLp_le_norm_chartReading_zero`: for a chart partition, the `L²(μ)` norm is
  bounded by the chart norm of order `0`.
* `TauCeti.chartSobolevSpaceZeroEquivLp`: the isomorphism `H⁰(M) ≃ L²(M, μ)` extending the
  identity of smooth functions (`TauCeti.chartSobolevSpaceZeroEquivLp_toChartSobolevSpace`).
* `TauCeti.chartSobolevToLp`: the injection `H^s(M) → L²(M, μ)` for `s ≥ 0`, a compact operator
  for `s > 0` (`TauCeti.isCompactOperator_chartSobolevToLp`).
* `TauCeti.range_chartSobolevToLp_subset`: the images of the `H^s(M)` in `L²(M, μ)` decrease.
* `TauCeti.exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp`: an element of `L²(M, μ)` is
  smooth exactly when it lies in the image of every `H^s(M)`, `s ≥ 0`.
* `TauCeti.inner_chartSobolevToLp_eq_of_forall_integral_inner_eq`: extensions of formally adjoint
  operators are adjoint in `L²(μ)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds, defined through a partition of unity and charts).
-/

public section

noncomputable section

open Set MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### Comparisons in one chart -/

section Chart

variable [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include hμ he in
/-- **Functions on a chart dominated by a function on `M` are bounded in `Lᵖ`.** For a measure `μ`
with smooth positive density, a compact subset `K` of the target of a chart `e` and a constant `D`,
there is a constant `C` such that every continuous function `f` on `ℝⁿ` supported in `K` with
`‖f (e x)‖ ≤ D ‖g x‖` on the chart source, for a function `g` on `M`, satisfies
`‖f‖_{Lᵖ} ≤ C ‖g‖_{Lᵖ(μ)}`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (D : ℝ) (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ (f : CoordinateSpace n → F) (g : M → G), Continuous f →
      Function.support f ⊆ K → (∀ x ∈ e.source, ‖f (e x)‖ ≤ D * ‖g x‖) →
        eLpNorm f p volume ≤ C * eLpNorm g p μ := by
  obtain ⟨a, -, ha, -, hle, -⟩ := hμ.exists_measure_le_smul he hK hKe
  have he' : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  refine ⟨(a ^ (1 / p).toReal).toNNReal * D.toNNReal, fun f g hf hfK hfg ↦ ?_⟩
  have hf' : AEStronglyMeasurable f ((μ.restrict e.source).map e) := hf.aestronglyMeasurable
  have hfe : ∀ᵐ x ∂μ.restrict e.source, ‖(f ∘ e) x‖ ≤ D * ‖g x‖ :=
    (ae_restrict_iff' e.open_source.measurableSet).2 (.of_forall hfg)
  calc eLpNorm f p volume = eLpNorm f p (volume.restrict K) :=
        (eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hfK).symm
    _ ≤ a ^ (1 / p).toReal • eLpNorm f p ((μ.restrict e.source).map e) :=
        eLpNorm_le_of_measure_le_smul hle
    _ = a ^ (1 / p).toReal • eLpNorm (f ∘ e) p (μ.restrict e.source) := by
        rw [eLpNorm_map_measure hf' he']
    _ ≤ a ^ (1 / p).toReal • (ENNReal.ofReal D * eLpNorm g p (μ.restrict e.source)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf'.comp_aemeasurable he') hfe p
    _ ≤ a ^ (1 / p).toReal • (ENNReal.ofReal D * eLpNorm g p μ) := by
        grw [eLpNorm_restrict_le g p μ e.source]
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal
          (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ha), ENNReal.ofNNReal_toNNReal,
          smul_eq_mul, mul_assoc]

end Chart

/-! ### Comparison of the norms on a compact manifold -/

variable [CompactSpace M] [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-! ### The isomorphism `H⁰(M) ≃ L²(M, μ)` -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-! ### The Sobolev spaces of nonnegative order in `L²(M, μ)` -/

section ToLp

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)

end ToLp

end TauCeti
