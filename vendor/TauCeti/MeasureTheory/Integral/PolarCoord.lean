/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/PolarCoord.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Polar integration over a closed annulus

The polar-coordinate change of variables for a translated closed annulus is the integral on
`[a, b] × [-π, π]` with radial Jacobian `r`, when `a ≥ 0`; for its closed upper half
`{z | z₀.im ≤ z.im}` it is the integral on `[a, b] × [0, π]`
(`Complex.integral_comp_polarCoord_symm_Icc_zero_pi`). The two angular endpoints have
measure zero, so the closed polar rectangle gives the same integral as the slit-plane chart.
This form of Mathlib's `Complex.integral_comp_polarCoord_symm` is suitable for combining polar
integration with Green's formula on a rectangle, without extending a map across the inner disc.
For a density in a real normed space that is integrable on the closed annulus,
`TauCeti.integral_annulus_eq_integral_circleMap` expresses the same integral as an iterated
integral with the radial variable outermost, and
`TauCeti.integral_upperHalfAnnulus_eq_integral_circleMap` does the same on its closed upper half,
with the angular variable running over `[0, π]`. The complex polar pullback with radial Jacobian is
integrable on the polar chart exactly when the planar function is integrable
(`TauCeti.integrableOn_comp_complexPolarCoord_symm_iff`). For a radial function,
`TauCeti.integral_fun_norm_complex` reduces the integral over `ℂ` to `2π` times its radial
integral against `r`; for instance, the integral of `(1 + |w|²)⁻¹` over the closed disc of
radius `a` is `π log (1 + a²)` (`TauCeti.setIntegral_closedBall_inv_one_add_sq_norm`).
For a function of `|w|²` times a monomial `w ^ a * conj w ^ b`,
`TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow` separates the angle from the radius: the
integral vanishes unless `a = b`, and is then `π` times an integral in `t = |w|²`;
`TauCeti.setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow` is the same on a disc about `0`.

The identity `LinearMap.apply_exp_circleMap_sub_swap` evaluates the alternating part of a
bilinear pairing on the radial and angular vectors as its value on `1` and `Complex.I`,
multiplied by the radial Jacobian. The vector formulas live in
`TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

open Complex

/-- A constant-radius slice of the translated polar map is the circle parametrization. -/
theorem add_polarCoord_symm_eq_circleMap (z₀ : ℂ) (p : ℝ × ℝ) :
    z₀ + Complex.polarCoord.symm p = circleMap z₀ p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

/-- A polar point whose radius lies in a nonnegative closed interval maps into the annulus. -/
theorem add_polarCoord_symm_mem_annulus (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc a b) :
    z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  rw [add_polarCoord_symm_eq_circleMap]
  exact circleMap_mem_setOf_le_norm_sub_le ha hp p.2

/-- The alternating part of a bilinear map, after a real-linear map `L`, evaluated
on the radial and angular polar-coordinate vectors is the radius times its value on `1` and `I`.
The identity holds for every real radius, including zero and negative radii. -/
theorem _root_.LinearMap.apply_exp_circleMap_sub_swap
    {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (L : ℂ →ₗ[ℝ] V) (r θ : ℝ) :
    B (L (Complex.exp (θ * I))) (L (circleMap 0 r θ * I)) -
        B (L (circleMap 0 r θ * I)) (L (Complex.exp (θ * I))) =
      r • (B (L 1) (L I) - B (L I) (L 1)) := by
  have he : Complex.exp (θ * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    simp [Complex.exp_mul_I, real_smul]
  have hI : circleMap 0 r θ * I = (-r * Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • I := by
    apply Complex.ext <;> simp [circleMap, Complex.exp_mul_I]
  rw [he, hI]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  match_scalars <;> linarith [congrArg (r * ·) (Real.sin_sq_add_cos_sq θ)]

end TauCeti

namespace Complex

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Polar integration over a region `S` whose polar points in the slit-plane chart are exactly
those of `[a, b] × T`, for an angular set `T` that agrees almost everywhere with its part in
`(-π, π)`. -/
private theorem integral_comp_polarCoord_symm_prod (f : ℂ → W) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {T : Set ℝ} (hT : MeasurableSet T) (hTae : Ioo (-π) π ∩ T =ᵐ[volume] T) {S : Set ℂ}
    (hS : MeasurableSet S)
    (hST : ∀ r θ, 0 < r → θ ∈ Ioo (-π) π →
      (z₀ + Complex.polarCoord.symm (r, θ) ∈ S ↔ r ∈ Icc a b ∧ θ ∈ T)) :
    (∫ p in Icc a b ×ˢ T, p.1 • f (z₀ + Complex.polarCoord.symm p)) = ∫ z in S, f z := by
  rw [← integral_indicator hS, ← integral_add_left_eq_self (S.indicator f) z₀,
    ← Complex.integral_comp_polarCoord_symm]
  have hEq : EqOn (fun p : ℝ × ℝ ↦ p.1 • S.indicator f (z₀ + Complex.polarCoord.symm p))
      ((Icc a b ×ˢ T).indicator (fun p : ℝ × ℝ ↦ p.1 • f (z₀ + Complex.polarCoord.symm p)))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only
    by_cases h : z₀ + Complex.polarCoord.symm (r, θ) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hST r θ hr hθ).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hST r θ hr hθ).2 h), smul_zero]
  rw [setIntegral_congr_fun (by simp [_root_.polarCoord_target]; measurability) hEq,
    setIntegral_indicator (measurableSet_Icc.prod hT)]
  have he : _root_.polarCoord.target ∩ (Icc a b ×ˢ T) =
      (Ioi 0 ∩ Icc a b) ×ˢ (Ioo (-π) π ∩ T) := by
    ext ⟨r, θ⟩
    simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod]
    tauto
  have hrad : Ioi (0 : ℝ) ∩ Icc a b =ᵐ[volume] Icc a b :=
    (Ioi_ae_eq_Ici.inter .rfl).trans
      (inter_eq_right.mpr (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).eventuallyEqSet
  rw [he, Measure.volume_eq_prod]
  exact setIntegral_congr_set (Measure.set_prod_ae_eq hrad hTae).symm

/-- Polar integration over the closed annulus of radii `a` and `b` about `z₀`, with radial
Jacobian `p.1`, including the disc case `a = 0`. The angular interval includes both endpoints,
whose contribution is null. -/
theorem integral_comp_polarCoord_symm_Icc (f : ℂ → W) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    (∫ p in Icc (a, -π) (b, π), p.1 • f (z₀ + Complex.polarCoord.symm p)) =
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z := by
  have hS : MeasurableSet {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    (TauCeti.isCompact_setOf_le_norm_sub_le z₀ a b).isClosed.measurableSet
  rw [Icc_prod_eq]
  refine integral_comp_polarCoord_symm_prod f z₀ ha measurableSet_Icc ?_ hS
    fun r θ hr hθ ↦ ?_
  · rw [inter_eq_left.2 Ioo_subset_Icc_self]
    exact Ioo_ae_eq_Icc
  · simp only [mem_ofPred_eq, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hr]
    exact ⟨fun h ↦ ⟨h, Ioo_subset_Icc_self hθ⟩, And.left⟩

end Complex

namespace TauCeti

open Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped ComplexConjugate

end TauCeti
