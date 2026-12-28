/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/Hadamard/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Smooth Hadamard factorization

This file develops the first-order factorization of a smooth map through displacement from a
basepoint. It is the analytic input for identifying point derivations on a finite-dimensional
smooth manifold with tangent vectors.

The factor `hadamardFactor f x y`, the averaged derivative of `f` along the segment from `x` to
`y`, depends smoothly on `x` and `y` jointly, and also on a parameter when `f` does
(`ContDiff.contDiff_hadamardFactor_param`). Since `hadamardFactor f x x` is the derivative of `f`
at `x`, it is invertible for all `x` and `y` near a point where the derivative of `f` is
invertible (`ContDiff.exists_mem_nhds_isUnit_hadamardFactor`), and it stays within `C` of a linear
map `A` when the derivative of `f` does along the segment (`norm_hadamardFactor_sub_le`). So when
the derivative of `f` stays within `‖A⁻¹‖⁻¹ / 2` of a linear equivalence `A` everywhere, all
derivatives and Hadamard factors of `f` are invertible
(`ContDiff.isUnit_fderiv_and_hadamardFactor_of_nnNorm_fderiv_sub_le`).
For a family `Φ : P × D → F` and a basis `b` of `D` it gives Hadamard division in the second
variable: the difference `Φ (p, y) - Φ (p, 0)` is `∑ i, b.repr y i • G i (p, y)` with each `G i`
jointly `C^k` when `Φ` is `C^(k + 1)` (`ContDiff.exists_contDiff_sub_eq_sum_smul`). For `D = ℝ`
this reads `Φ (p, h) - Φ (p, 0) = h • D (p, h)` (`ContDiff.exists_contDiff_sub_eq_smul`); after
the substitution `τ = b² - h`, a function of `(τ, b)` vanishing on the parabola `τ = b²` is
`(b² - τ) • Q (τ, b)` (`ContDiff.exists_contDiff_eq_sq_sub_smul`). On `ℝ^ι`, a function
vanishing on the face `c i = 0` of the closed orthant near a point is `c i • H c` on the orthant
there, with `H` smooth near that point (`ContDiff.exists_eventually_eq_smul_of_eventually_eq_zero`);
this is how smooth invariant functions of the squared moduli of complex coordinates are divided by
one of them.

Its higher-order analogue is `TauCeti.taylorRemainderFactor n f x y`, the averaged `(n + 1)`-st
derivative of `f` along the segment from `x` to `y` with the weight of Taylor's integral remainder.
Evaluated on `n + 1` copies of `y - x`, it is the remainder of the Taylor expansion of order `n`
of `f` at `x`, and it depends smoothly on `y`. Expanding the increment in a basis turns this
remainder into a combination of products of `n + 1` coordinate functions vanishing at `x`, which
is how the powers of the vanishing ideal of a point are described by vanishing derivatives. In one
variable, a function vanishing to second order at `0` is `a ^ 2 • Q a` for a smooth `Q`
(`ContDiff.exists_contDiff_eq_sq_smul`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Topology unitInterval

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weighted average of `g` along the segment from `x` to `x + v`. -/
noncomputable def segmentAverage (w : ℝ → ℝ) (g : E → F) (x v : E) : F :=
  ∫ t in (0 : ℝ)..1, w t • g (x + t • v)

/-- A weighted segment average written as an integral over the compact unit interval. -/
theorem segmentAverage_eq_integral_Icc (w : ℝ → ℝ) (g : E → F) (x : E) :
    segmentAverage w g x = fun v ↦ ∫ t in Set.Icc (0 : ℝ) 1, w t • g (x + t • v) := by
  funext v
  rw [segmentAverage, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

/-- Weighted segment averages of a jointly `C^n` family are jointly `C^n` in the parameter and
the displacement. -/
theorem ContDiff.contDiff_segmentAverage_param
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ∞} {w : ℝ → ℝ} {g : P × E → F}
    (hg : ContDiff ℝ n g) (hw : IntervalIntegrable w volume 0 1) (x : E) :
    ContDiff ℝ n (fun p : P × E ↦ segmentAverage w (fun y ↦ g (p.1, y)) x p.2) := by
  have hwi : IntegrableOn w (Set.Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hw
  rw [← contDiffOn_univ]
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    ((integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hwi)
    continuous_subtypeVal isOpen_univ
    ((hg.comp (by fun_prop :
      ContDiff ℝ n (fun p : (P × E) × ℝ ↦ (p.1.1, x + p.2 • p.1.2)))).contDiffOn)
    (fun _ _ _ ↦ Set.mem_univ _)).congr fun v _ ↦ ?_
  rw [segmentAverage, TauCeti.intervalIntegral_eq_integral_unitInterval]
  rfl

/-- At zero displacement, a weighted segment average is the integral of the weight times the
value of the integrand at the basepoint. -/
@[simp]
theorem segmentAverage_zero [CompleteSpace F] (w : ℝ → ℝ) (g : E → F) (x : E) :
    segmentAverage w g x 0 = (∫ t in (0 : ℝ)..1, w t) • g x := by
  rw [segmentAverage]
  simp only [smul_zero, add_zero]
  exact intervalIntegral.integral_smul_const w (g x)

namespace TauCeti

end TauCeti

open TauCeti
