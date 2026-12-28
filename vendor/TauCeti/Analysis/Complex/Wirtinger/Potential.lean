/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Wirtinger/Potential.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local solutions of the inhomogeneous Cauchy–Riemann equation

The Cauchy transform gives a right inverse for `bar∂` on compactly supported `Cⁿ`
functions into a complex Banach space, for `n ≥ 1`. Cutting off the source inside an
open set gives a solution on any compact subset, hence near any specified point of an open
domain, with the same regularity.
This supplies integrating factors for scalar Cauchy–Riemann equations.

The construction uses the right-inverse identity in `TauCeti.Analysis.Complex.Pompeiu.Basic`,
where the transform normalized by `(2π)⁻¹` inverts `2 bar∂`.

The same construction works for families. Cut off a family `f`, jointly `C^n` on `s ×ˢ U` for an
open set `U ⊆ ℂ`, by a fixed smooth function of the plane variable which equals `1` near a
compact set `K ⊆ U`. Its normalized transform (`TauCeti.Analysis.Complex.Pompeiu.Parameter`) is
a family `u`, jointly `C^n` on `s ×ˢ univ`, with `bar∂ (u p) = f p` near `K` for every parameter
`p ∈ s`. The cutoff does not depend on the parameter, so `s` need not be shrunk, and `u` is
holomorphic in those parameters in which `f` is. This is the one-variable step of the
`bar∂`-Poincaré lemma on polydiscs, which solves in one conjugate variable while keeping smooth
dependence on some of the other variables and holomorphic dependence on the rest.

## Main results

* `IsCompact.exists_contDiff_conjWirtingerDeriv_apply_one_eq`: a solution of `bar∂ g = f` on a
  compact subset of the domain of `f`.
* `TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eventually_eq`: a local solution of
  `bar∂ g = f` near a point of the domain of `f`.
* `TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le`: a solution of
  `bar∂ g = a` on a closed disc `|z - c| ≤ r` with `‖g‖ ≤ 4 R B` there, for a source bounded by
  `B` on a larger disc `|z - c| < R`.
* `TauCeti.exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le`: a function
  with `‖bar∂ F‖ ≤ ε` on the disc `|z - c| < R` is within `4 R ε` of a holomorphic function on
  every smaller closed disc.
* `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eventually_eq_with_param`: local
  solutions of `bar∂ u = f` depending smoothly on parameters.
* `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eventually_eq_with_holomorphic_param`:
  local solutions depending smoothly on some parameters and holomorphically on the others.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter I, Theorem 1.2.2.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0,
  §§1–2 (the `bar∂`-Poincaré lemma in one and in several variables, where the solution depends
  holomorphically on the remaining variables).
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real Convolution ContDiff

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {n : ℕ∞}

/-- A compactly supported `Cⁿ` source, for `n ≥ 1`, has a global `Cⁿ` `bar∂` primitive. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eq_of_hasCompactSupport {f : ℂ → W}
    (hn : 1 ≤ n) (hf : ContDiff ℝ n f) (hfc : HasCompactSupport f) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ z, conjWirtingerDeriv g z 1 = f z :=
  ⟨cauchyTransform f, hfc.contDiff_cauchyTransform hf,
    hfc.conjWirtingerDeriv_cauchyTransform (hf.of_le (by exact_mod_cast hn))⟩

/-- A `Cⁿ` source on an open set `U ⊆ ℂ`, for `n ≥ 1`, admits a global `Cⁿ` function whose `bar∂`
agrees with the source on any compact subset `K ⊆ U`. -/
theorem _root_.IsCompact.exists_contDiff_conjWirtingerDeriv_apply_one_eq {f : ℂ → W}
    {K U : Set ℂ} (hK : IsCompact K) (hn : 1 ≤ n) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ z ∈ K, conjWirtingerDeriv g z 1 = f z := by
  obtain ⟨χ, hχ, -, hχK, hχc, hχU⟩ := hK.exists_contDiff_cutoff hU hKU
  obtain ⟨g, hg, heq⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eq_of_hasCompactSupport hn
    (hf.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by exact_mod_cast le_top)).contDiffOn hχU)
    hχc.smul_right
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  have hχz : χ z = 1 := interior_subset (hχK hz)
  rw [heq, hχz, one_smul]

/-! ### Bounded solutions on discs -/

section Disc

open Metric Function

end Disc

/-! ### Local solutions of `bar∂ u = f` with parameters -/

section LocalSolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {P : Type*} {χ : ℂ → ℝ}
  {U K : Set ℂ}

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

variable [CompleteSpace F]

end LocalSolution

end TauCeti
