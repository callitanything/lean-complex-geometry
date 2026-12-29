/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/ContinuousMap/ZeroAtInfty/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Scalar actions, pointwise operators, and reindexing on `C₀(α, β)`

Mathlib equips the space `C₀(α, β)` of continuous functions vanishing at infinity with the sup
distance and, for normed fields, with a normed-space structure. This file supplies the structure
needed for scalar actions beyond normed fields, together with pointwise operators and reindexing
equivalences:

* `ZeroAtInftyContinuousMap.instIsBoundedSMul`: a bounded scalar action on `β` induces one on
  `C₀(α, β)`, so for instance `C₀(α, R)` is a module with contractive action over a seminormed
  ring `R`;
* `ZeroAtInftyContinuousMap.instDistribMulAction`: a distributive monoid action on an
  additive topological monoid `β` where each fixed scalar acts continuously induces a distributive
  monoid action on `C₀(α, β)`;
* `ZeroAtInftyContinuousMap.instContinuousConstSMul`: a distributive scalar action on an
  additive uniform group `β` where each fixed scalar acts continuously induces continuous
  fixed-scalar multiplication on `C₀(α, β)`;
* `ZeroAtInftyContinuousMap.smulConst`: the function `x ↦ f x • b` vanishing at infinity, for a
  scalar function `f : C₀(α, 𝕜)` and a fixed vector `b`;
* `ZeroAtInftyContinuousMap.norm_le` and `ZeroAtInftyContinuousMap.norm_eq_iSup_norm`: the norm
  on `C₀(α, β)` is the supremum of the pointwise norms, so a uniformly `r`-close function stays
  pointwise `r`-close (`ZeroAtInftyContinuousMap.add_apply_mem_ball_add_apply`);
* `ZeroAtInftyContinuousMap.evalCLM`: evaluation at a point as a continuous linear map over an
  arbitrary semiring of scalars;
* `ZeroAtInftyContinuousMap.toBCFₗᵢ`: the inclusion into bounded continuous functions as a linear
  isometry;
* `ZeroAtInftyContinuousMap.compLeftFamily`: a strongly continuous family `u : α → E →L[R] F` of
  continuous linear maps with a uniform bound `‖u x e‖ ≤ C * ‖e‖` acts pointwise as a continuous
  linear map `C₀(α, E) →L[R] C₀(α, F)`, by `f ↦ (x ↦ u x (f x))`;
* `ZeroAtInftyContinuousMap.compLeft`: its constant case, the postcomposition with one continuous
  linear map `u : E →L[R] F` with a uniform bound `‖u e‖ ≤ C * ‖e‖`;
* `ZeroAtInftyContinuousMap.congrLeft` and `ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv`: a
  homeomorphism `α ≃ₜ β` induces a linear isometry equivalence `C₀(α, E) ≃ₗᵢ[R] C₀(β, E)` and a
  norm-preserving star-algebra equivalence `C₀(α, δ) ≃⋆ₐ[R] C₀(β, δ)`;
* `ContinuousMap.isometry_liftZeroAtInfty` and `ContinuousMap.liftZeroAtInftyStarAlgEquiv`: on a
  compact space `α`, lifting `C(α, A)` to `C₀(α, A)` is an isometric star-algebra equivalence.

With `α` discrete these are the basic structures of the model space `C₀(I, R)` of
nonarchimedean functional analysis over normed rings; its coordinate structure is developed in
`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete`.
-/

public section

open scoped ZeroAtInfty BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

variable {α β : Type*} [TopologicalSpace α]

section PseudoMetric

variable [PseudoMetricSpace β] [Zero β]

/-- A bounded scalar action on `β` induces a bounded scalar action on `C₀(α, β)`. In particular
`C₀(α, R)` has a contractive scalar action of a seminormed ring `R`. -/
instance instIsBoundedSMul {𝕜 : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] [SMulZeroClass 𝕜 β]
    [IsBoundedSMul 𝕜 β] : IsBoundedSMul 𝕜 C₀(α, β) where
  dist_smul_pair' c f g := dist_smul_pair c f.toBCF g.toBCF
  dist_pair_smul' c₁ c₂ f := dist_pair_smul c₁ c₂ f.toBCF

end PseudoMetric

/-- A distributive monoid action on an additive topological monoid in which each fixed scalar acts
continuously induces a pointwise distributive monoid action on `C₀(α, β)`. -/
instance instDistribMulAction [TopologicalSpace β] [AddMonoid β] [ContinuousAdd β]
    {R : Type*} [Monoid R] [DistribMulAction R β] [ContinuousConstSMul R β] :
    DistribMulAction R C₀(α, β) :=
  fast_instance% FunLike.distribMulAction

section SMulConst

variable [TopologicalSpace β] [Zero β] {𝕜 : Type*} [TopologicalSpace 𝕜] [Zero 𝕜]
  [SMulWithZero 𝕜 β] [ContinuousSMul 𝕜 β]

end SMulConst

section Normed

variable [SeminormedAddCommGroup β]

/-- The norm of a function vanishing at infinity bounds the norm of each of its values. -/
theorem norm_coe_le_norm (f : C₀(α, β)) (x : α) : ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

/-- The norm of a function vanishing at infinity is bounded by `C ≥ 0` exactly when each of its
values is. -/
theorem norm_le {f : C₀(α, β)} {C : ℝ} (hC : 0 ≤ C) : ‖f‖ ≤ C ↔ ∀ x, ‖f x‖ ≤ C :=
  f.toBCF.norm_le hC

end Normed

section Eval

variable [PseudoMetricSpace β] [AddCommMonoid β] [ContinuousAdd β]
  (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 β] [ContinuousConstSMul 𝕜 β]

/-- Evaluation at a point, as a continuous linear map `C₀(α, β) →L[𝕜] β`. -/
def evalCLM (x : α) : C₀(α, β) →L[𝕜] β where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const (F := α →ᵇ β) x).comp isometry_toBCF.continuous

/-- `evalCLM 𝕜 x` evaluates at `x`. -/
@[simp]
theorem evalCLM_apply (x : α) (f : C₀(α, β)) : evalCLM 𝕜 x f = f x := (rfl)

end Eval

section ToBCF

variable [SeminormedAddCommGroup β] (𝕜 : Type*) [PseudoMetricSpace 𝕜] [Semiring 𝕜] [Module 𝕜 β]
  [IsBoundedSMul 𝕜 β]

end ToBCF

section Comparison

variable {β R E F : Type*} [TopologicalSpace β] [SeminormedAddCommGroup E]

variable [Semiring R] [Module R E] [ContinuousConstSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousConstSMul R F]

/-- **Pointwise action of a strongly continuous family.** A family `u : α → E →L[R] F` of
continuous linear maps that is strongly continuous (`x ↦ u x e` is continuous for every `e`) and
uniformly bounded by `‖u x e‖ ≤ C * ‖e‖` acts on `C₀(α, E)` by `f ↦ (x ↦ u x (f x))`, giving a
continuous linear map `C₀(α, E) →L[R] C₀(α, F)`. Its constant case is `compLeft`. -/
def compLeftFamily (u : α → E →L[R] F) (hu : ∀ e, Continuous fun x => u x e)
    (hC : ∃ C, ∀ x e, ‖u x e‖ ≤ C * ‖e‖) : C₀(α, E) →L[R] C₀(α, F) :=
  let L : C₀(α, E) →ₗ[R] C₀(α, F) :=
    { toFun f :=
        { toFun x := u x (f x)
          continuous_toFun := by
            obtain ⟨C, hC⟩ := hC
            exact AddMonoidHomClass.continuous_apply_of_bound hu hC (map_continuous f)
          zero_at_infty' := by
            obtain ⟨C, hC⟩ := hC
            refine squeeze_zero_norm (fun x => hC x (f x)) ?_
            simpa using (zero_at_infty f).norm.const_mul C }
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  { L with
    cont := by
      obtain ⟨C, hC⟩ := hC
      refine AddMonoidHomClass.continuous_of_bound L (max C 0) fun f ↦
        (norm_le (by positivity)).2 fun x ↦ (hC x (f x)).trans ?_
      exact mul_le_mul (le_max_left C 0) (norm_coe_le_norm f x) (norm_nonneg _)
        (le_max_right C 0) }

/-- `compLeftFamily u hu hC` applies `u x` at each point `x`. -/
@[simp]
theorem compLeftFamily_apply (u : α → E →L[R] F) (hu : ∀ e, Continuous fun x => u x e)
    (hC : ∃ C, ∀ x e, ‖u x e‖ ≤ C * ‖e‖) (f : C₀(α, E)) (x : α) :
    compLeftFamily u hu hC f x = u x (f x) := (rfl)

/-- A uniform bound `C` for the family `u` is also a bound for its pointwise action. -/
theorem norm_compLeftFamily_apply_le (u : α → E →L[R] F) (hu : ∀ e, Continuous fun x => u x e)
    (hC : ∃ C, ∀ x e, ‖u x e‖ ≤ C * ‖e‖) {C : ℝ} (hCu : ∀ x e, ‖u x e‖ ≤ C * ‖e‖)
    (f : C₀(α, E)) : ‖compLeftFamily u hu hC f‖ ≤ C * ‖f‖ := by
  rcases le_or_gt 0 C with hC₀ | hC₀
  · exact (norm_le (by positivity)).2 fun x ↦
      (hCu x (f x)).trans (mul_le_mul_of_nonneg_left (norm_coe_le_norm f x) hC₀)
  · have hf : ∀ x, ‖f x‖ = 0 := fun x ↦ by
      have h1 := (norm_nonneg (u x (f x))).trans (hCu x (f x))
      nlinarith [norm_nonneg (f x)]
    have h0 : ‖f‖ = 0 := le_antisymm ((norm_le le_rfl).2 fun x ↦ (hf x).le) (norm_nonneg _)
    rw [h0, mul_zero]
    exact (norm_le le_rfl).2 fun x ↦ by simpa [hf x] using (hCu x (f x))

end Comparison

section StarFunctoriality

variable {R β γ δ : Type*} [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]

end StarFunctoriality

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section CompactLift

variable {R α β E A : Type*} [TopologicalSpace α] [CompactSpace α]

end CompactLift

end ContinuousMap
