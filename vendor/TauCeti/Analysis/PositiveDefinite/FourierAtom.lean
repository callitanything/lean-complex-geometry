/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PositiveDefinite/FourierAtom.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Fourier atoms

This file records the spatial Fourier atom used by the positive-definite and Bochner APIs.
It uses Mathlib's `2π` Fourier convention.

## Main declarations

* `TauCeti.fourierAtom`: the spatial atom `v ↦ exp (-2πi⟪v, q⟫)`.
* `TauCeti.posSemidef_fourierAtom`: the subtraction kernel attached to a
  Fourier atom is positive definite.
* `TauCeti.continuous_fourierAtom`: Fourier atoms are continuous in the spatial variable.
* `TauCeti.contDiff_fourierAtom`: Fourier atoms are smooth in the spatial variable.
* `TauCeti.contDiff_uncurry_fourierAtom`: Fourier atoms are jointly smooth in the frequency and
  the spatial variable.
* `TauCeti.norm_iteratedFDeriv_fourierAtom_le`: the `k`-th derivative of the Fourier atom at
  frequency `q` has norm at most `(2π ‖q‖) ^ k`.
* `Real.norm_iteratedFDeriv_fourierChar_inner_le`: the same bound `(2π ‖η‖) ^ k` for the plane
  wave `x ↦ 𝐞 ⟪x, η⟫ = TauCeti.fourierAtom (-η) x`.
* `TauCeti.norm_iteratedFDeriv_one_sub_fourierAtom_le`: for `‖q‖ ≤ 1`, the derivatives of
  `1 - fourierAtom q` at `v` are `O((1 + ‖v‖) ‖q‖)`.
* `TauCeti.contDiff_tsum_smul_fourierAtom`: a series of Fourier atoms with coefficients decaying
  faster than every power of the frequency is smooth.
* `TauCeti.continuous_and_isPositiveDefiniteSub_fourierAtom`: the Fourier atom
  `v ↦ fourierAtom v ξ` is continuous and positive definite.
* `TauCeti.norm_fourierAtom`: Fourier atoms have unit norm.
* `TauCeti.integrable_fourierAtom`: Fourier atoms are integrable against a finite measure.
* `TauCeti.fourierAtom_add_left` and `TauCeti.fourierAtom_add_right`: a Fourier atom is an
  additive character of each argument.
* `TauCeti.fourierAtom_nsmul_right`: natural multiples of the spatial argument give powers.
* `TauCeti.inner_eq_of_fourierAtom_eq`: atoms with phases in `(-1/2, 1/2)` agree only when
  the phases agree.
* `TauCeti.fourierAtom_zero_left` and `TauCeti.fourierAtom_zero_right`: a Fourier atom is `1`
  when either argument is `0`.
-/

public section

open Complex ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Fourier atom at frequency `q`, using Mathlib's `2π` Fourier convention. -/
public noncomputable def fourierAtom (q : V) (v : V) : ℂ :=
  (Real.fourierChar (-(inner ℝ v q)) : ℂ)

/-- The `Real.fourierChar` form of a Fourier atom. -/
theorem fourierAtom_eq_fourierChar (q : V) (v : V) :
    fourierAtom q v = (Real.fourierChar (-(inner ℝ v q)) : ℂ) :=
  by simp [fourierAtom]

/-- The raw exponential form of a Fourier atom. -/
@[simp]
theorem fourierAtom_apply (q : V) (v : V) :
    fourierAtom q v =
      Complex.exp (-2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ v q : ℝ) : ℂ)) := by
  rw [fourierAtom_eq_fourierChar, Real.fourierChar_apply]
  congr 1
  norm_num [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Fourier atoms take values on the unit circle.

Not a `@[simp]` lemma: `simp` rewrites the atom through `fourierAtom_apply` first, and the
simpNF linter reports the tagged form as unusable for the same reason as
`fourierAtom_zero_left`. -/
theorem norm_fourierAtom (q v : V) : ‖fourierAtom q v‖ = 1 := by
  rw [fourierAtom_eq_fourierChar, Circle.norm_coe]

/-- Fourier atoms are continuous in the spatial variable. -/
theorem continuous_fourierAtom (q : V) : Continuous (fourierAtom q) := by
  convert
    (by fun_prop :
      Continuous fun v : V => ((Real.fourierChar (-(inner ℝ v q)) : Circle) : ℂ)) using 1
  ext v
  exact (fourierAtom_eq_fourierChar q v).symm

section ContDiff

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : WithTop ℕ∞}

/-- Fourier atoms are jointly smooth in the frequency and the spatial variable. -/
theorem contDiff_uncurry_fourierAtom : ContDiff ℝ n (Function.uncurry (fourierAtom (V := W))) := by
  simp_rw [Function.uncurry_def, fourierAtom_eq_fourierChar]
  exact (contDiff_inner.comp (contDiff_snd.prodMk contDiff_fst)).neg.fourierChar

/-- Fourier atoms are smooth in the spatial variable. -/
theorem contDiff_fourierAtom (q : W) : ContDiff ℝ n (fourierAtom q) :=
  contDiff_uncurry_fourierAtom.comp (contDiff_const.prodMk contDiff_id)

/-- The `k`-th derivative of the Fourier atom at frequency `q` has norm at most `(2π ‖q‖) ^ k`. -/
theorem norm_iteratedFDeriv_fourierAtom_le (q v : W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fourierAtom q) v‖ ≤ (2 * Real.pi * ‖q‖) ^ k := by
  -- The atom is `exp ∘ ℓ` for the real-linear phase `ℓ y = -2πi ⟪q, y⟫`.
  let ℓ : W →L[ℝ] ℂ := (-(2 * Real.pi * I)) • (ofRealCLM.comp (innerSL ℝ q))
  have hℓ (y : W) : ℓ y = -2 * ((Real.pi : ℝ) : ℂ) * I * ((inner ℝ y q : ℝ) : ℂ) := by
    simp [ℓ, real_inner_comm]
  have hatom : fourierAtom q = fun y ↦ Complex.exp (ℓ y) := by
    ext y
    rw [fourierAtom_apply, hℓ]
  have hnorm : ‖ℓ‖ ≤ 2 * Real.pi * ‖q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have h : ‖ℓ y‖ = 2 * Real.pi * |inner ℝ y q| := by
      rw [hℓ]
      simp [abs_of_pos Real.pi_pos]
    calc ‖ℓ y‖ ≤ 2 * Real.pi * (‖q‖ * ‖y‖) := by
          rw [h]
          gcongr
          exact abs_real_inner_le_norm y q |>.trans_eq (mul_comm _ _)
      _ = 2 * Real.pi * ‖q‖ * ‖y‖ := by ring
  have hv : ‖Complex.exp (ℓ v)‖ = 1 := by
    rw [← norm_fourierAtom q v, hatom]
  rw [hatom]
  refine (ℓ.norm_iteratedFDeriv_cexp_comp_le k v).trans ?_
  rw [hv, one_mul]
  gcongr

open scoped ContDiff in
/-- A series `v ↦ ∑ i, b i • fourierAtom (q i) v` of Fourier atoms is smooth when its coefficients
decay faster than every power of the frequency: `∑ i, (1 + ‖q i‖) ^ k ‖b i‖ < ∞` for every `k`. -/
theorem contDiff_tsum_smul_fourierAtom {ι : Type*} {b : ι → ℂ} {q : ι → W}
    (hb : ∀ k : ℕ, Summable fun i ↦ (1 + ‖q i‖) ^ k * ‖b i‖) :
    ContDiff ℝ ∞ fun v ↦ ∑' i, b i • fourierAtom (q i) v := by
  refine contDiff_tsum (fun i ↦ (contDiff_fourierAtom (q i)).const_smul (b i))
    (v := fun k i ↦ (2 * Real.pi) ^ k * ((1 + ‖q i‖) ^ k * ‖b i‖))
    (fun k _ ↦ (hb k).mul_left _) fun k i v _ ↦ ?_
  rw [iteratedFDeriv_const_smul_apply' (contDiff_fourierAtom _).contDiffAt, norm_smul]
  calc ‖b i‖ * ‖iteratedFDeriv ℝ k (fourierAtom (q i)) v‖
      ≤ ‖b i‖ * (2 * Real.pi * ‖q i‖) ^ k := by
        gcongr
        exact norm_iteratedFDeriv_fourierAtom_le _ _ _
    _ ≤ ‖b i‖ * ((2 * Real.pi) ^ k * (1 + ‖q i‖) ^ k) := by
        rw [mul_pow]
        gcongr
        linarith
    _ = _ := by ring

end ContDiff

end TauCeti
