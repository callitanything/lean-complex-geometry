/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Laurent/Series.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TauCeti.Analysis.Complex.Laurent.Basic
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Topology.MetricSpace.EBall

/-!
# Convergent Laurent series on concentric annuli

Let `E` be a complex normed space. This file defines convergent Laurent series on open concentric
annuli `Metric.eball c R \ Metric.closedBall c r` (`0 ≤ r`, `ENNReal.ofReal r < R`, including
punctured open disks when `r = 0`, exteriors of closed disks when `R = ⊤`, and the whole punctured
plane `ℂ \ {c}` when `r = 0` and `R = ⊤`) and establishes their analytic properties.

Any integer-indexed Laurent series that converges pointwise on an open annulus automatically has
summable norm bounds `∑_{n ∈ ℤ} ‖a n‖ * ρ ^ n < ∞` on every interior circle `ρ ∈ (r, R)` and
converges uniformly on every closed concentric subannulus. For complete `E`, it splits on the open
annulus as `f = laurentPosPart a c + laurentNegPart a c`, where `laurentPosPart a c` converges as a
formal power series on the entire outer disk `Metric.eball c R` and `laurentNegPart a c` is
complex-analytic on the entire exterior `(Metric.closedBall c r)ᶜ` and vanishes at infinity. When
all negative-degree coefficients vanish on a punctured disk (`r = 0`), updating `f` at `c` with
`a 0` extends `f` to a power-series-analytic function on all of `Metric.eball c R`.

Circle-integral coefficient extraction, uniqueness, Laurent's theorem for holomorphic functions on
annuli, removable-singularity characterization, and term-by-term differentiation are developed in
`TauCeti.Analysis.Complex.Laurent.Expansion`.

## Main definitions

* `TauCeti.HasLaurentSeriesOnAnnulus f a c r R`: `0 ≤ r`, `ENNReal.ofReal r < R`, and the
  integer-indexed series `∑_{n ∈ ℤ} (w - c) ^ n • a n` has sum `f w` at every point `w` of the open
  annulus `Metric.eball c R \ Metric.closedBall c r`.
* `TauCeti.laurentPosPowerSeries a`: the formal multilinear power series with `n`-th coefficient
  `a n` (`n : ℕ`), which equals `cauchyPowerSeries f c R` for `a = circleLaurentCoeff f c R`.
* `TauCeti.laurentPosPart a c`: the nonnegative sum `w ↦ ∑' n : ℕ, (w - c) ^ n • a n`.
* `TauCeti.laurentNegPart a c`: the principal sum
  `w ↦ ∑' n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))`.

## Main results

* `HasFPowerSeriesOnBall.hasLaurentSeriesOnAnnulus`: views a formal power series on
  `Metric.eball c R` as a Laurent series on `Metric.eball c R \ {c}` with vanishing negative
  coefficients.
* `TauCeti.HasLaurentSeriesOnAnnulus.summable_norm_mul_zpow` and
  `TauCeti.HasLaurentSeriesOnAnnulus.tendstoUniformlyOn_closedAnnulus`: automatic absolute
  summability on interior circles and uniform convergence on closed concentric subannuli.
* `TauCeti.HasLaurentSeriesOnAnnulus.hasFPowerSeriesOnBall_laurentPosPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.tendstoUniformlyOn_laurentNegPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.analyticOnNhd_laurentNegPart`, and
  `TauCeti.HasLaurentSeriesOnAnnulus.tendsto_laurentNegPart_cocompact`: convergence and analyticity
  of the positive part on `Metric.eball c R` and of the negative part on `(Metric.closedBall c r)ᶜ`
  (uniform on `(Metric.ball c r')ᶜ` for `r' > r`), with vanishing at infinity.
* `TauCeti.HasLaurentSeriesOnAnnulus.eq_laurentPosPart_add_laurentNegPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.eventuallyEq_laurentPosPart_add_laurentNegPart`, and
  `TauCeti.HasLaurentSeriesOnAnnulus.analyticOnNhd`: Laurent splitting on the open annulus (as a
  germ on `𝓝[≠] c` for punctured disks) and analyticity of the sum on the open annulus.
* `TauCeti.HasLaurentSeriesOnAnnulus.hasFPowerSeriesOnBall_update_of_neg_eq_zero`:
  removable-singularity extension across `c` when negative coefficients vanish.

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics 11,
  Springer, 2nd edition, 1978, Chapter V, §1.
* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.2.
-/

public section

open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `HasLaurentSeriesOnAnnulus f a c r R` states that `0 ≤ r`, `ENNReal.ofReal r < R`, and at every
point `w` of the open concentric annulus `Metric.eball c R \ Metric.closedBall c r` the
integer-indexed Laurent series `∑_{n ∈ ℤ} (w - c) ^ n • a n` has sum `f w`.

When `r = 0`, `Metric.closedBall c 0 = {c}`, so the domain is the punctured open disk
`Metric.eball c R \ {c}` (or the whole punctured plane `ℂ \ {c}` when `R = ⊤`). -/
structure HasLaurentSeriesOnAnnulus (f : ℂ → E) (a : ℤ → E) (c : ℂ) (r : ℝ) (R : ℝ≥0∞) : Prop where
  /-- The inner radius is nonnegative, excluding the center `c` from the open annulus. -/
  r_nonneg : 0 ≤ r
  /-- The open annulus is nonempty. -/
  r_lt : ENNReal.ofReal r < R
  /-- Pointwise convergence of the integer-indexed Laurent series on the open annulus. -/
  hasSum : ∀ {w : ℂ}, w ∈ eball c R \ closedBall c r →
    HasSum (fun n : ℤ => (w - c) ^ n • a n) (f w)

/-- The formal multilinear power series whose `n`-th coefficient is `a n` (`n : ℕ`), representing
the nonnegative part of a Laurent series. -/
noncomputable def laurentPosPowerSeries (a : ℤ → E) : FormalMultilinearSeries ℂ ℂ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)

/-- The `n`-th scalar coefficient of `laurentPosPowerSeries a` is `a n`. -/
@[simp]
theorem coeff_laurentPosPowerSeries (a : ℤ → E) (n : ℕ) :
    (laurentPosPowerSeries a).coeff n = a n := by
  simp [laurentPosPowerSeries, FormalMultilinearSeries.coeff]

/-- Evaluating `laurentPosPowerSeries a n` on the constant tuple `fun _ => y` yields `y ^ n • a n`.
-/
theorem laurentPosPowerSeries_apply (a : ℤ → E) (n : ℕ) (y : ℂ) :
    laurentPosPowerSeries a n (fun _ => y) = y ^ n • a n := by
  simp [laurentPosPowerSeries]

/-- The nonnegative-degree sum `∑' n : ℕ, (w - c) ^ n • a n` of a Laurent series. -/
noncomputable def laurentPosPart (a : ℤ → E) (c w : ℂ) : E :=
  ∑' n : ℕ, (w - c) ^ n • a n

/-- The negative-degree (principal) sum `∑' n : ℕ, (w - c) ^ (-(n + 1)) • a (-(n + 1))` of a
Laurent series. -/
noncomputable def laurentNegPart (a : ℤ → E) (c w : ℂ) : E :=
  ∑' n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))

/-- Defining series formula for `laurentNegPart`. -/
theorem laurentNegPart_def (a : ℤ → E) (c w : ℂ) :
    laurentNegPart a c w = ∑' n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)) := (rfl)

namespace HasLaurentSeriesOnAnnulus

/-- The outer radius of a convergent Laurent series on an open annulus is strictly positive. -/
theorem outerRadius_pos {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) : 0 < R :=
  lt_of_le_of_lt zero_le h.r_lt

/-- Every convergent Laurent series on `Metric.eball c R \ Metric.closedBall c r` admits an
interior circle radius `ρ` with `r < ρ` and `ENNReal.ofReal ρ < R`. -/
theorem exists_radius {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    ∃ ρ : ℝ, r < ρ ∧ ENNReal.ofReal ρ < R :=
  let ⟨ρ, _, hrρ, hρR⟩ := ENNReal.lt_iff_exists_real_btwn.1 h.r_lt
  ⟨ρ, (ENNReal.ofReal_lt_ofReal_iff'.1 hrρ).1, hρR⟩

/-- Restriction of a Laurent series expansion to a concentric subannulus. -/
theorem mono {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r r' : ℝ} {R R' : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hr : r ≤ r') (hR : R' ≤ R)
    (hrR' : ENNReal.ofReal r' < R') :
    HasLaurentSeriesOnAnnulus f a c r' R' where
  r_nonneg := h.r_nonneg.trans hr
  r_lt := hrR'
  hasSum hw := h.hasSum ⟨eball_subset_eball hR hw.1,
    fun hmem => hw.2 (closedBall_subset_closedBall hr hmem)⟩

/-- Given `r' > r`, every convergent Laurent series on `Metric.eball c R \ Metric.closedBall c r`
admits an interior circle radius `ρ` with `r < ρ`, `ρ < r'`, and `ENNReal.ofReal ρ < R`. -/
theorem exists_radius_lt {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r r' : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrr' : r < r') :
    ∃ ρ : ℝ, r < ρ ∧ ρ < r' ∧ ENNReal.ofReal ρ < R := by
  have hr'_pos : 0 < r' := h.r_nonneg.trans_lt hrr'
  have hmin : ENNReal.ofReal r < min (ENNReal.ofReal r') R :=
    lt_min ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hrr') h.r_lt
  obtain ⟨ρ, hrρ, hρmin⟩ := (h.mono le_rfl (min_le_right _ _) hmin).exists_radius
  exact ⟨ρ, hrρ, (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mp (lt_min_iff.mp hρmin).1,
    (lt_min_iff.mp hρmin).2⟩

/-- The radius of convergence of the nonnegative formal power series `laurentPosPowerSeries a` is
at least the outer radius `R`. -/
theorem le_radius_laurentPosPowerSeries {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    R ≤ (laurentPosPowerSeries a).radius := by
  refine le_of_forall_lt fun q hqR => ?_
  obtain ⟨q', hq'max, hq'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (max_lt h.r_lt hqR)
  have hrq' : r < (q' : ℝ) :=
    (ENNReal.ofReal_lt_coe_iff h.r_nonneg).mp ((le_max_left _ _).trans_lt hq'max)
  have hq'_pos : 0 < (q' : ℝ) := h.r_nonneg.trans_lt hrq'
  have hqq' : q < (q' : ℝ≥0∞) := (le_max_right _ _).trans_lt hq'max
  let w₁ : ℂ := c + (q' : ℝ)
  have hw₁ : w₁ ∈ eball c R \ closedBall c r :=
    sphere_subset_eball_sdiff_closedBall hrq' (by simpa using hq'R)
      (by simp [w₁, abs_of_pos hq'_pos])
  have htend₁ : Tendsto (fun n : ℕ => ‖laurentPosPowerSeries a n‖ * (q' : ℝ) ^ n) atTop (𝓝 0) := by
    have hcof := ((h.hasSum hw₁).summable.tendsto_cofinite_zero.comp
      Nat.cast_injective.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hcof
    refine hcof.congr fun n => ?_
    simp [w₁, zpow_natCast, norm_smul, abs_of_pos hq'_pos, mul_comm]
  exact hqq'.trans_le ((laurentPosPowerSeries a).le_radius_of_tendsto htend₁)

/-- Auxiliary formal power series in the inverted coordinate `(w - c)⁻¹`, with zero constant term
and `(n + 1)`-th coefficient `a (-(n + 1))`. -/
private noncomputable def negCoordPowerSeries (a : ℤ → E) : FormalMultilinearSeries ℂ ℂ E
  | 0 => 0
  | n + 1 => ContinuousMultilinearMap.mkPiRing ℂ (Fin (n + 1)) (a (-((n : ℤ) + 1)))

private theorem negCoordPowerSeries_apply_zero (a : ℤ → E) (u : ℂ) :
    negCoordPowerSeries a 0 (fun _ => u) = 0 := (rfl)

private theorem negCoordPowerSeries_apply_succ (a : ℤ → E) (n : ℕ) (u : ℂ) :
    negCoordPowerSeries a (n + 1) (fun _ => u) = u ^ (n + 1) • a (-((n : ℤ) + 1)) := by
  simp [negCoordPowerSeries]

private theorem norm_negCoordPowerSeries_succ (a : ℤ → E) (n : ℕ) :
    ‖negCoordPowerSeries a (n + 1)‖ = ‖a (-((n : ℤ) + 1))‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (a (-((n : ℤ) + 1)))

private theorem le_radius_negCoordPowerSeries {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    ENNReal.ofReal ρ⁻¹ ≤ (negCoordPowerSeries a).radius := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let w₂ : ℂ := c + ρ
  have hw₂ : w₂ ∈ eball c R \ closedBall c r :=
    sphere_subset_eball_sdiff_closedBall hrρ hρR (by simp [w₂, abs_of_pos hρ_pos])
  have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
    intro m n hmn; dsimp only at hmn; omega
  have htend_succ :
      Tendsto (fun n : ℕ => ‖negCoordPowerSeries a (n + 1)‖ * (ρ⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have hcof := ((h.hasSum hw₂).summable.tendsto_cofinite_zero.comp hinj.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hcof
    refine hcof.congr fun n => ?_
    simp only [Function.comp_def, norm_negCoordPowerSeries_succ, inv_pow, ← zpow_negSucc,
      Int.negSucc_eq]
    simp [w₂, norm_smul, abs_of_pos hρ_pos, mul_comm]
  let ρnn : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.2 hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ⁻¹ := rfl
  have hrad : (ρnn : ℝ≥0∞) ≤ (negCoordPowerSeries a).radius :=
    (negCoordPowerSeries a).le_radius_of_tendsto (r := ρnn)
      ((tendsto_add_atTop_iff_nat 1).mp htend_succ)
  rwa [← ENNReal.ofReal_coe_nnreal, hcoe] at hrad

private theorem inv_sub_mem_eball_radius_negCoordPowerSeries
    {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    (w - c)⁻¹ ∈ eball (0 : ℂ) (negCoordPowerSeries a).radius := by
  have hrw : r < dist w c := not_le.mp (mt mem_closedBall.mpr hw)
  obtain ⟨ρ, hrρ, hρw, hρR⟩ := h.exists_radius_lt hrw
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  refine eball_subset_eball (h.le_radius_negCoordPowerSeries hrρ hρR) ?_
  rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
  have hnorm : ‖(w - c)⁻¹‖ < ρ⁻¹ := by
    rw [norm_inv]
    exact inv_strictAnti₀ hρ_pos (by simpa only [dist_eq_norm] using hρw)
  exact ENNReal.coe_lt_ofReal.mpr hnorm

private theorem radius_negCoordPowerSeries_pos
    {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    0 < (negCoordPowerSeries a).radius := by
  have hw : c + ((r + 1 : ℝ) : ℂ) ∉ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [h.r_nonneg])]
    linarith
  exact zero_le.trans_lt (mem_eball.mp (h.inv_sub_mem_eball_radius_negCoordPowerSeries hw))

section CompleteSpace

variable [CompleteSpace E]

/-- The positive-degree part of a Laurent series on `Metric.eball c R \ Metric.closedBall c r`
converges as a formal power series on the entire open disk `Metric.eball c R`, including at `c`. -/
theorem hasFPowerSeriesOnBall_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    HasFPowerSeriesOnBall (laurentPosPart a c) (laurentPosPowerSeries a) c R where
  r_le := h.le_radius_laurentPosPowerSeries
  r_pos := h.outerRadius_pos
  hasSum {y} hy := by
    have hp := (laurentPosPowerSeries a).hasSum
      (eball_subset_eball h.le_radius_laurentPosPowerSeries hy)
    rw [FormalMultilinearSeries.sum] at hp
    simpa only [laurentPosPowerSeries_apply, laurentPosPart, add_sub_cancel_left] using hp

/-- The nonnegative part `laurentPosPart a c` has convergent series throughout `Metric.eball c R`.
-/
theorem hasSum_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    HasSum (fun n : ℕ => (w - c) ^ n • a n) (laurentPosPart a c w) := by
  simpa only [laurentPosPowerSeries_apply] using
    h.hasFPowerSeriesOnBall_laurentPosPart.hasSum_sub hw

/-- The nonnegative part `laurentPosPart a c` is complex-analytic on the entire disk
`Metric.eball c R`. -/
theorem analyticOnNhd_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    AnalyticOnNhd ℂ (laurentPosPart a c) (eball c R) :=
  h.hasFPowerSeriesOnBall_laurentPosPart.analyticOnNhd

/-- The nonnegative part `laurentPosPart a c` is complex-differentiable on the entire disk
`Metric.eball c R`. -/
theorem differentiableOn_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    DifferentiableOn ℂ (laurentPosPart a c) (eball c R) :=
  h.analyticOnNhd_laurentPosPart.differentiableOn

private theorem hasSum_negCoordPowerSeries_sum
    {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)))
      ((negCoordPowerSeries a).sum (w - c)⁻¹) := by
  have hp := (negCoordPowerSeries a).hasSum (h.inv_sub_mem_eball_radius_negCoordPowerSeries hw)
  rw [← hasSum_nat_add_iff' 1] at hp
  simpa only [Finset.sum_range_one, negCoordPowerSeries_apply_zero, sub_zero,
    negCoordPowerSeries_apply_succ, inv_pow, ← zpow_negSucc, Int.negSucc_eq] using hp

private theorem laurentNegPart_eq_negCoordPowerSeries_sum
    {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    laurentNegPart a c w = (negCoordPowerSeries a).sum (w - c)⁻¹ := by
  rw [laurentNegPart]
  exact (h.hasSum_negCoordPowerSeries_sum hw).tsum_eq

/-- The negative part `laurentNegPart a c` converges at every point outside `Metric.closedBall c r`
(in particular on the whole punctured plane `ℂ \ {c}` when `r = 0`). -/
theorem hasSum_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)))
      (laurentNegPart a c w) := by
  rw [h.laurentNegPart_eq_negCoordPowerSeries_sum hw]
  exact h.hasSum_negCoordPowerSeries_sum hw

/-- The negative part `laurentNegPart a c` is complex-analytic on `(Metric.closedBall c r)ᶜ`
(the whole punctured plane `ℂ \ {c}` when `r = 0`). -/
theorem analyticOnNhd_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    AnalyticOnNhd ℂ (laurentNegPart a c) (closedBall c r)ᶜ := by
  intro w₀ hw₀
  have hfp := (negCoordPowerSeries a).hasFPowerSeriesOnBall h.radius_negCoordPowerSeries_pos
  have han_sum : AnalyticAt ℂ (negCoordPowerSeries a).sum (w₀ - c)⁻¹ :=
    hfp.analyticOnNhd _ (h.inv_sub_mem_eball_radius_negCoordPowerSeries hw₀)
  have hw₀_ne : w₀ - c ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp (h.r_nonneg.trans_lt (not_le.mp (mt mem_closedBall.mpr hw₀))))
  have hinv_an : AnalyticAt ℂ (fun z : ℂ => (z - c)⁻¹) w₀ :=
    ((analyticAt_id (𝕜 := ℂ)).fun_sub analyticAt_const).fun_inv hw₀_ne
  refine (AnalyticAt.comp (f := fun z : ℂ => (z - c)⁻¹) (x := w₀) han_sum hinv_an).congr ?_
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw₀] with z hz
  exact (h.laurentNegPart_eq_negCoordPowerSeries_sum hz).symm

/-- The negative part `laurentNegPart a c` is complex-differentiable on `(Metric.closedBall c r)ᶜ`.
-/
theorem differentiableOn_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    DifferentiableOn ℂ (laurentNegPart a c) (closedBall c r)ᶜ :=
  h.analyticOnNhd_laurentNegPart.differentiableOn

/-- The negative part `laurentNegPart a c` vanishes at infinity (`Filter.cocompact ℂ`). -/
theorem tendsto_laurentNegPart_cocompact {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    Tendsto (laurentNegPart a c) (cocompact ℂ) (𝓝 0) := by
  have h0_mem : (0 : ℂ) ∈ eball (0 : ℂ) (negCoordPowerSeries a).radius :=
    mem_eball_self h.radius_negCoordPowerSeries_pos
  have hcont0 : ContinuousAt (negCoordPowerSeries a).sum 0 :=
    (negCoordPowerSeries a).continuousOn.continuousAt (isOpen_eball.mem_nhds h0_mem)
  have hsum0 : (negCoordPowerSeries a).sum 0 = 0 := by
    rw [FormalMultilinearSeries.sum, tsum_eq_single 0]
    · exact negCoordPowerSeries_apply_zero a 0
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [negCoordPowerSeries_apply_succ]
      simp
  have hinv : Tendsto (fun z : ℂ => (z - c)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)
  have hcomp : Tendsto (fun z : ℂ => (negCoordPowerSeries a).sum (z - c)⁻¹) (cocompact ℂ) (𝓝 0) :=
    hsum0 ▸ hcont0.tendsto.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [(isCompact_closedBall c r).compl_mem_cocompact] with z hz
  exact (h.laurentNegPart_eq_negCoordPowerSeries_sum hz).symm

/-- On the open annulus, `f` splits as the sum of its nonnegative and negative Laurent parts. -/
theorem eq_laurentPosPart_add_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R \ closedBall c r) :
    f w = laurentPosPart a c w + laurentNegPart a c w := by
  have hp : HasSum (fun n : ℕ => (w - c) ^ (n : ℤ) • a (n : ℤ)) (laurentPosPart a c w) := by
    simpa only [zpow_natCast] using h.hasSum_laurentPosPart hw.1
  have hn := h.hasSum_laurentNegPart hw.2
  exact (h.hasSum hw).unique (hp.of_nat_of_neg_add_one hn)

end CompleteSpace

end HasLaurentSeriesOnAnnulus

end TauCeti
