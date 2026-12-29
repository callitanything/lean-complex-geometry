/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Compact/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Tactic.NoncommRing

/-!
# Compact operators on quotients and bounded sequences

This file records sequential consequences of compactness for bounded sequences in seminormed
spaces. These give the subsequence and separation arguments used in Riesz theory for compact
perturbations of the identity. It also shows that the compact operators form a two-sided ideal of
the algebra of bounded operators, that a compact operator descends to a compact operator on the
quotient by a submodule of its kernel, and characterizes compact operators into complete spaces by
total boundedness of the image of a closed ball; in particular the range of a compact operator is
separable.

The ideal property also controls perturbations that are compact only relative to an operator `T`:
if `K T` is compact, then replacing `F` by `F + K` keeps `(F² - 1) T` compact, provided `[F, T]`
is compact, and keeps `[F, T]` compact when `T K` is compact as well. These are the rules behind
the compact perturbations of Fredholm modules.

## Main declarations

* `IsCompactOperator.mul_left`, `IsCompactOperator.mul_right`: products of a compact operator
  with a bounded operator, on either side, are compact.
* `ContinuousLinearMap.isCompactOperator_sub_comm`: `f - g` is compact exactly when `g - f` is.
* `ContinuousLinearMap.isCompactOperator_add_commutator`,
  `ContinuousLinearMap.isCompactOperator_add_mul_self_sub_one_mul`: the conditions `[F, T]` and
  `(F² - 1) T` compact survive perturbing `F` by an operator `K` compact relative to `T`.
* `IsCompactOperator.exists_subseq_tendsto`: a compact operator sends a bounded sequence
  to a sequence with a convergent subsequence.
* `IsCompactOperator.exists_dist_lt_of_norm_le`: a compact operator cannot keep the
  images of a bounded sequence pairwise separated.
* `IsCompactOperator.liftQL`: the operator induced by a compact operator on a quotient by a
  submodule of its kernel is compact.
* `IsCompactOperator.totallyBounded_image_closedBall`: a compact operator maps closed balls to
  totally bounded sets.
* `IsCompactOperator.isSeparable_range`: the range of a compact operator is separable.
* `ContinuousLinearMap.norm_mkQL_span_comp_le_of_isCover`: quotienting the target by the span of
  the centres of an `ε`-cover of the image of the unit ball leaves an operator of norm at most
  `‖c‖ ε`, for any scalar `c` with `1 < ‖c‖`.
* `ContinuousLinearMap.exists_finiteDimensional_quotient_norm_le`: a compact operator becomes
  arbitrarily small after quotienting its target by a finite-dimensional subspace.
* `IsCompactOperator.finiteDimensional_of_norm_le_mul_norm`: a compact additive map bounded below
  has finite-dimensional domain over a complete nontrivially normed field.
* `isCompactOperator_iff_totallyBounded_image_closedBall`: a linear map into a complete space is
  compact exactly when it maps a closed ball of positive radius to a totally bounded set.
* `isCompactOperator_of_denseRange_of_forall_exists_dist_le`: an operator into a complete space
  is compact when, for every `ε > 0`, its values on the points of norm less than `1` of a dense
  family lie within `ε` of a totally bounded set.

## References

* R. Kress, *Linear Integral Equations*, Theorem 2.26.
-/

public section

namespace IsCompactOperator

open Filter
open scoped Topology

section Mul

variable {R : Type*} [Semiring R] {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]

end Mul

variable {𝕜₁ 𝕜₂ X Y : Type*} [NontriviallyNormedField 𝕜₁] [SeminormedRing 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [SeminormedAddCommGroup X] [NormedSpace 𝕜₁ X] [AddCommMonoid Y]
  [Module 𝕜₂ Y] {K : X →ₛₗ[σ₁₂] Y}
variable {R : ℝ} {u : ℕ → X}

/-- A compact operator sends a bounded sequence to a sequence with a convergent subsequence. -/
theorem exists_subseq_tendsto [TopologicalSpace Y] [ContinuousConstSMul 𝕜₂ Y]
    [FirstCountableTopology Y] (hK : IsCompactOperator K) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (y : Y) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun k => K (u (ψ k))) atTop (𝓝 y) := by
  obtain ⟨S, hS, hSsub⟩ := hK.image_closedBall_subset_compact R
  obtain ⟨y, -, ψ, hψ, hψy⟩ :=
    hS.tendsto_subseq fun n => hSsub ⟨u n, by simpa using hu n, rfl⟩
  exact ⟨y, ψ, hψ, hψy⟩

/-- A compact operator cannot keep the images of a bounded sequence pairwise separated: some
two indices `m < n` always have images within any prescribed positive distance. -/
theorem exists_dist_lt_of_norm_le [PseudoMetricSpace Y] [ContinuousConstSMul 𝕜₂ Y]
    (hK : IsCompactOperator K) (hu : ∀ n, ‖u n‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ m n, m < n ∧ dist (K (u m)) (K (u n)) < ε := by
  obtain ⟨y, ψ, hψ, hψy⟩ := hK.exists_subseq_tendsto hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hψy.cauchySeq ε hε
  exact ⟨ψ N, ψ (N + 1), hψ N.lt_succ_self, dist_comm (K (u (ψ N))) _ ▸ hN _ N.le_succ⟩

section Quotient

variable {R₁ R₂ M N : Type*} [Ring R₁] [Ring R₂] {σ : R₁ →+* R₂} [AddCommGroup M] [Module R₁ M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [AddCommGroup N] [Module R₂ N]
  [TopologicalSpace N]

end Quotient

end IsCompactOperator

namespace ContinuousLinearMap

section Sub

variable {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] {σ₁₂ : R₁ →+* R₂} {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R₁ M₁] [TopologicalSpace M₂]
  [AddCommGroup M₂] [IsTopologicalAddGroup M₂] [Module R₂ M₂]

end Sub

section Perturbation

variable {R : Type*} [Ring R] {M : Type*} [TopologicalSpace M] [AddCommGroup M]
  [IsTopologicalAddGroup M] [Module R M]

end Perturbation

end ContinuousLinearMap

section TotallyBounded

variable {𝕜₁ 𝕜₂ M₁ M₂ : Type*} [NontriviallyNormedField 𝕜₁] [SeminormedRing 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [SeminormedAddCommGroup M₁] [NormedSpace 𝕜₁ M₁]
  [UniformSpace M₂] [AddCommMonoid M₂] [Module 𝕜₂ M₂] [ContinuousConstSMul 𝕜₂ M₂]
  {f : M₁ →ₛₗ[σ₁₂] M₂}

/-- A compact operator maps every closed ball to a totally bounded set. -/
theorem IsCompactOperator.totallyBounded_image_closedBall (hf : IsCompactOperator f) (r : ℝ) :
    TotallyBounded (f '' Metric.closedBall 0 r) := by
  obtain ⟨K, hK, hfK⟩ := hf.image_closedBall_subset_compact r
  exact hK.totallyBounded.subset hfK

/-- A linear map into a complete space is a compact operator exactly when it maps a closed ball of
positive radius to a totally bounded set. -/
theorem isCompactOperator_iff_totallyBounded_image_closedBall [CompleteSpace M₂]
    (f : M₁ →ₛₗ[σ₁₂] M₂) {r : ℝ} (hr : 0 < r) :
    IsCompactOperator f ↔ TotallyBounded (f '' Metric.closedBall 0 r) :=
  ⟨fun hf ↦ hf.totallyBounded_image_closedBall r, fun hf ↦
    (isCompactOperator_iff_image_closedBall_subset_compact f hr).mpr
      ⟨_, hf.closure.isCompact_of_isClosed isClosed_closure, subset_closure⟩⟩

end TotallyBounded

namespace ContinuousLinearMap

open Metric Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped NNReal in
/-- If `N` is an `ε`-cover of the image of the closed unit ball under `T`, then quotienting the
target by the span of `N` leaves an operator of norm at most `‖c‖ ε`, for every scalar `c` with
`1 < ‖c‖`. -/
theorem norm_mkQL_span_comp_le_of_isCover (T : E →L[𝕜] F) {ε : ℝ≥0} {N : Set F}
    (hN : IsCover ε ((T : E → F) '' closedBall 0 1) N) {c : 𝕜} (hc : 1 < ‖c‖) :
    ‖(Submodule.span 𝕜 N).mkQL ∘L T‖ ≤ ‖c‖ * ε := by
  -- Compare norms on the shell `1 / ‖c‖ ≤ ‖x‖ < 1`.
  refine opNorm_le_of_shell one_pos (by positivity) hc fun x hx₁ hx₂ ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 <| hN.subset_iUnion_closedBall <|
    mem_image_of_mem T (mem_closedBall_zero_iff.2 hx₂.le)
  have hqy : (Submodule.span 𝕜 N).mkQL y = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hy)
  calc ‖((Submodule.span 𝕜 N).mkQL ∘L T) x‖ = ‖(Submodule.span 𝕜 N).mkQL (T x - y)‖ := by
        rw [map_sub, hqy, sub_zero, comp_apply]
    _ ≤ ‖T x - y‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ ε := by rw [← dist_eq_norm]; exact mem_closedBall.1 hxy
    _ = ‖c‖ * ε * (1 / ‖c‖) := by field_simp
    _ ≤ ‖c‖ * ε * ‖x‖ := by gcongr

/-- A compact operator becomes arbitrarily small after quotienting its target by a
finite-dimensional subspace. No finite-rank approximation hypothesis is required. -/
theorem exists_finiteDimensional_quotient_norm_le (K : E →L[𝕜] F)
    (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule 𝕜 F, FiniteDimensional 𝕜 W ∧ ‖W.mkQL.comp K‖ ≤ ε := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc₀ : 0 < ‖c‖ := one_pos.trans hc
  -- Cover the image of the unit ball by finitely many balls of radius `ε / ‖c‖`; their centres
  -- span `W`.
  obtain ⟨N, -, hNfin, hN⟩ := exists_finite_isCover_of_totallyBounded
    (Real.toNNReal_pos.2 (div_pos hε hc₀)).ne'
    (hK.totallyBounded_image_closedBall (f := K.toLinearMap) 1)
  refine ⟨Submodule.span 𝕜 N, FiniteDimensional.span_of_finite 𝕜 hNfin, ?_⟩
  refine (K.norm_mkQL_span_comp_le_of_isCover hN hc).trans_eq ?_
  rw [Real.coe_toNNReal _ (div_pos hε hc₀).le]
  field_simp

end ContinuousLinearMap

section DenseApproximation

open Metric Set

variable {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

end DenseApproximation

end
