/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/WeaklyHolomorphic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.MeasureTheory.Integral.Circle.Integral
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.Seminorm.Basic

/-!
# Weakly holomorphic functions are holomorphic

Let `E` be a complex Banach space, `U ⊆ ℂ` open and `f : ℂ → E`. If `z ↦ ℓ (f z)` is complex
differentiable on `U` for every continuous linear functional `ℓ` on `E`, then `f` itself is
complex differentiable on `U`. This lets holomorphy of vector-valued functions, such as resolvents
and other operator-valued functions, be checked one scalar functional at a time.

The proof has two steps.

* Weak differentiability gives continuity, on any set `U`. Along a sequence `zₙ → c` in `U` the
  difference quotients of `f` at `c` are bounded after applying any functional, so the uniform
  boundedness principle (`TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded`) bounds their
  norms, which makes `f` continuous at `c`.
* For `U` open, being continuous, `f` has a Banach-valued Cauchy integral over every small circle
  in `U`, and this integral is analytic inside the circle. Continuous linear functionals commute
  with circle integrals (`ContinuousLinearMap.circleIntegral_comp_comm`), so the scalar Cauchy
  integral formula shows that every functional takes the same value on `f` and on its Cauchy
  integral. These functionals separate points, so `f` agrees with its Cauchy integral near each
  point of `U`.

Completeness of `E` is used only in the last step, where the vector-valued integral is formed.

## Main results

* `TauCeti.continuousWithinAt_of_forall_dual_differentiableWithinAt`: weak differentiability
  within a set at a point implies continuity within the set at that point.
* `TauCeti.continuousOn_of_forall_dual_differentiableOn`: weak differentiability on any set
  implies continuity, even when `E` is not complete.
* `TauCeti.differentiableOn_of_forall_dual`: weak holomorphy on an open set implies holomorphy.
* `TauCeti.differentiableOn_of_continuousOn_of_forall_comp`: a continuous function is holomorphic
  as soon as its composites with a jointly injective family of continuous linear maps are.
* `TauCeti.differentiableOn_iff_forall_dual`, `TauCeti.differentiable_iff_forall_dual`: the
  equivalence of holomorphy and weak holomorphy.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 3.31.
-/

public section

open Complex Metric Set Filter Topology

open scoped Real NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

variable {f : ℂ → E} {U : Set ℂ}

/-- **Holomorphy can be tested along a jointly injective family of continuous linear maps.** Let
`f` be continuous on the open set `U` with values in a complex Banach space `E`, and let
`L i : E →L[ℂ] G` be continuous linear maps into a complex Banach space `G` whose kernels meet
only in `0`. If every composite `z ↦ L i (f z)` is complex differentiable on `U`, then so is `f`.

Unlike `TauCeti.differentiableOn_of_forall_dual`, the family need not consist of all continuous
linear functionals, for instance the pairings of a space of distributions with test functions;
continuity of `f` is then assumed rather than deduced. -/
theorem differentiableOn_of_continuousOn_of_forall_comp [CompleteSpace E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] {ι : Type*} (L : ι → E →L[ℂ] G)
    (hL : ∀ x, (∀ i, L i x = 0) → x = 0) (hcont : ContinuousOn f U)
    (hf : ∀ i, DifferentiableOn ℂ (fun z ↦ L i (f z)) U) (hU : IsOpen U) :
    DifferentiableOn ℂ f U := by
  intro c hc
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU c hc
  obtain ⟨R, hR, hRε⟩ : ∃ R : ℝ≥0, 0 < R ∧ (R : ℝ) < ε :=
    ⟨(ε / 2).toNNReal, by simpa using hε, by rw [Real.coe_toNNReal _ (by positivity)]; linarith⟩
  have hRU : closedBall c R ⊆ U := (closedBall_subset_ball hRε).trans hεU
  have hsphere : sphere c R ⊆ U := sphere_subset_closedBall.trans hRU
  -- On `ball c R`, `f` agrees with its Banach-valued Cauchy integral, because every `L i` does by
  -- the Cauchy integral formula in `G`.
  have heq : ∀ z ∈ ball c R,
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, R), (w - z)⁻¹ • f w = f z := by
    intro z hz
    have hne : ∀ w ∈ sphere c (R : ℝ), w - z ≠ 0 := fun w hw ↦
      sub_ne_zero.2 fun h ↦ (mem_ball.1 hz).ne (h ▸ mem_sphere.1 hw)
    have hint : CircleIntegrable (fun w ↦ (w - z)⁻¹ • f w) c R :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hne).smul
        (hcont.mono hsphere)).circleIntegrable R.coe_nonneg
    refine sub_eq_zero.1 (hL _ fun i ↦ ?_)
    rw [map_sub, map_smul, ← (L i).circleIntegral_comp_comm hint, sub_eq_zero]
    simp only [map_smul]
    exact ((hf i).mono (closure_ball c (NNReal.coe_ne_zero.2 hR.ne') ▸ hRU)).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  have hps := hasFPowerSeriesOn_cauchy_integral
    ((hcont.mono hsphere).circleIntegrable R.coe_nonneg) hR
  refine (hps.analyticAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (NNReal.coe_pos.2 hR))] with z hz
  exact (heq z hz).symm

end TauCeti
