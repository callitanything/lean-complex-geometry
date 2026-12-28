/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Laurent/Expansion.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.Laurent.Series
import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Contour.Cauchy.Circle
import TauCeti.Topology.MetricSpace.EBall

/-!
# Laurent series expansion, uniqueness, removable singularities, and differentiation

Let `E` be a complex normed space. Building on the two-circle Cauchy integral formula from
`TauCeti.Analysis.Contour.Cauchy.Circle` and radius invariance of `TauCeti.circleLaurentCoeff`
from `TauCeti.Analysis.Complex.Laurent.Basic` together with `TauCeti.HasLaurentSeriesOnAnnulus`
from `TauCeti.Analysis.Complex.Laurent.Series`, this file proves:

1. **Cauchy-Laurent geometric expansions on circles** (without completeness): the nonnegative circle
   Laurent series on `C(c, R)` sums inside `Metric.ball c R` to the outer Cauchy integral, and the
   negative circle Laurent series on `C(c, r)` (`0 < r`) sums outside `Metric.closedBall c r` to
   minus the inner Cauchy integral, adapting Mathlib's
   `hasSum_two_pi_I_cauchyPowerSeries_integral` (by Yury Kudryashov) to the exterior of `C(c, r)`.
2. **Coefficient extraction and uniqueness** (for complete `E`): on every interior circle of radius
   `ρ ∈ (r, R)`, `circleLaurentCoeff f c ρ` recovers the coefficients of any convergent Laurent
   series of `f`, so Laurent series coefficients on an open annulus are unique.
3. **Laurent's theorem** (for complete `E`): every function continuous on an open concentric annulus
   `Metric.eball c R \ Metric.closedBall c r` (`0 ≤ r`, `ENNReal.ofReal r < R`, allowing `r = 0` and
   `R = ⊤`) and complex-differentiable outside a countable subset admits a convergent Laurent series
   with coefficients `circleLaurentCoeff f c ρ` for any `ρ ∈ (r, R)`.
4. **Removable-singularity characterization and global singular representatives** (for complete
   `E`): a convergent Laurent series on a punctured disk `Metric.eball c R \ {c}` agrees near `c`
   with a function analytic at `c` if and only if all negative-degree coefficients vanish (so two
   such series differ by an analytic germ exactly when their negative coefficients agree), and
   every punctured-neighborhood holomorphic germ splits into a global representative analytic on
   `{c}ᶜ` (vanishing along `Filter.cocompact ℂ`) plus a germ analytic at `c`.
5. **Term-by-term differentiation** (for complete `E`): differentiating a convergent Laurent series
   shifts coefficients by `n ↦ (n + 1) • a (n + 1)`.

## Main results

* `TauCeti.hasSum_circleLaurentCoeff_natCast` and
  `TauCeti.hasSum_circleLaurentCoeff_neg_add_one`: expansion of outer and inner Cauchy integrals.
* `TauCeti.HasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq` and
  `TauCeti.HasLaurentSeriesOnAnnulus.coeff_unique`: circle-integral coefficient formula and
  uniqueness of Laurent expansions.
* `TauCeti.circleLaurentCoeff_inv_sub_of_lt_norm`: the Laurent coefficients of a simple pole
  `(a - z)⁻¹` on a circle about `c` of radius `ρ` with `0 < ρ < ‖a - c‖`.
* `TauCeti.hasLaurentSeriesOnAnnulus_of_differentiable_off_countable`,
  `DifferentiableOn.hasLaurentSeriesOnAnnulus`,
  `DifferentiableOn.hasLaurentSeriesOnAnnulus_compl_singleton`, and
  `TauCeti.differentiableOn_iff_exists_hasLaurentSeriesOnAnnulus`: Laurent's theorem on concentric
  open annuli.
* `TauCeti.HasLaurentSeriesOnAnnulus.exists_analyticAt_eventuallyEq_iff` and
  `TauCeti.exists_analyticOnNhd_compl_singleton_tendsto_cocompact_sub_analyticAt`: removable
  singularities on punctured disks and global `{c}ᶜ`-analytic singular representatives.
* `TauCeti.HasLaurentSeriesOnAnnulus.exists_analyticAt_sub_eventuallyEq_iff` and
  `TauCeti.HasLaurentSeriesOnAnnulus.laurentNegPart_eq_iff`: equality of singular germs modulo
  analytic germs on punctured disks via negative Laurent coefficients and `laurentNegPart`.
* `TauCeti.HasLaurentSeriesOnAnnulus.deriv` and
  `TauCeti.HasLaurentSeriesOnAnnulus.hasSum_deriv`: term-by-term differentiation of Laurent series.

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

/-! ### Geometric series expansions of outer and inner Cauchy integrals -/

/-- For any circle-integrable function `f` on `C(c, R)` and any `w ∈ Metric.ball c R`, the
nonnegative circle Laurent series converges to the outer Cauchy integral
`(2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z`. -/
theorem hasSum_circleLaurentCoeff_natCast {f : ℂ → E} {c w : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hw : w ∈ ball c R) :
    HasSum (fun n : ℕ => (w - c) ^ n • circleLaurentCoeff f c R n)
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) := by
  have hw' : ‖w - c‖ < R := mem_ball_iff_norm.1 hw
  have hsum := hasSum_cauchyPowerSeries_integral hf hw'
  rw [add_sub_cancel] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [(cauchyPowerSeries f c R).apply_eq_pow_smul_coeff, circleLaurentCoeff_natCast]

/-- For any circle-integrable function `f` on `C(c, r)` (`0 < r`) and any `w` outside the closed
disk `Metric.closedBall c r`, the geometric series expansion of `(w - z)⁻¹` converges under the
circle integral to `∮ z in C(c, r), (w - z)⁻¹ • f z`. -/
theorem hasSum_circleIntegral_geometric_inv_sub {f : ℂ → E} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : CircleIntegrable f c r) (hw : r < dist w c) :
    HasSum (fun n : ℕ => ∮ z in C(c, r), ((z - c) / (w - c)) ^ n • (w - c)⁻¹ • f z)
      (∮ z in C(c, r), (w - z)⁻¹ • f z) := by
  have hw_norm : r < ‖w - c‖ := by simpa only [dist_eq_norm] using hw
  have hwc_pos : 0 < ‖w - c‖ := hr.trans hw_norm
  have hwc_ne : w - c ≠ 0 := norm_pos_iff.mp hwc_pos
  have hrw : r / ‖w - c‖ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hwc_pos.le, (div_lt_one hwc_pos).2 hw_norm⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => (r * ‖w - c‖⁻¹) * ‖f (circleMap c r θ)‖ * (r / ‖w - c‖) ^ n)
      (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · simp only [deriv_circleMap]
    apply_rules [MeasureTheory.AEStronglyMeasurable.smul, hf.def'.1] <;>
      apply Measurable.aestronglyMeasurable
    · fun_prop
    · fun_prop
    · fun_prop
  · refine Eventually.of_forall fun θ _ => ?_
    simp only [deriv_circleMap, circleMap_sub_center, norm_smul, norm_mul, norm_circleMap_zero,
      abs_of_pos hr, norm_I, mul_one, norm_pow, norm_div, norm_inv]
    exact le_of_eq (by ring)
  · exact Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one hrw.1 hrw.2).mul_left _
  · have hint :
        IntervalIntegrable (fun θ => ‖f (circleMap c r θ)‖) MeasureTheory.volume 0 (2 * π) :=
      hf.norm
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one hrw.1 hrw.2, mul_assoc] using
      (hint.const_mul (r * ‖w - c‖⁻¹)).mul_const (1 - r / ‖w - c‖)⁻¹
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    simp only [smul_smul]
    refine HasSum.smul_const ?_ _
    have hlt : ‖(circleMap c r θ - c) / (w - c)‖ < 1 := by
      simpa only [circleMap_sub_center, norm_div, norm_circleMap_zero, abs_of_pos hr] using hrw.2
    have hlim : (1 - (circleMap c r θ - c) / (w - c))⁻¹ * (w - c)⁻¹ =
        (w - circleMap c r θ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hwc_ne]
      ring
    rw [← hlim]
    exact (hasSum_geometric_of_norm_lt_one hlt).mul_right (w - c)⁻¹

/-- For any circle-integrable function `f` on `C(c, r)` (`0 < r`) and any `w` with `r < dist w c`,
the negative-degree circle Laurent series converges to minus the inner Cauchy integral
`-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)`. -/
theorem hasSum_circleLaurentCoeff_neg_add_one {f : ℂ → E} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : CircleIntegrable f c r) (hw : r < dist w c) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c r (-((n : ℤ) + 1)))
      (-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)) := by
  have hsum := (hasSum_circleIntegral_geometric_inv_sub hr hf hw).const_smul
    (2 * π * I : ℂ)⁻¹
  have hrhs : (2 * π * I : ℂ)⁻¹ • (∮ z in C(c, r), (w - z)⁻¹ • f z) =
      -((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z) := by
    have hcongr : (∮ z in C(c, r), (w - z)⁻¹ • f z) =
        ∮ z in C(c, r), (-1 : ℂ) • ((z - w)⁻¹ • f z) := by
      refine circleIntegral.integral_congr hr.le fun z _ => ?_
      have hneg : w - z = -(z - w) := by ring
      rw [hneg, inv_neg, neg_one_smul, neg_smul]
    rw [hcongr, circleIntegral.integral_smul, neg_one_smul, smul_neg]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n => ?_
  have hexp : -(-((n : ℤ) + 1)) - 1 = (n : ℤ) := by omega
  rw [circleLaurentCoeff_def, hexp, smul_comm ((w - c) ^ (-((n : ℤ) + 1))),
    ← circleIntegral.integral_smul]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z _ => ?_
  simp only [smul_smul, ← Int.negSucc_eq, zpow_negSucc, zpow_natCast, pow_succ, mul_inv,
    div_eq_mul_inv, mul_pow, inv_pow]
  congr 1
  ring

/-! ### Coefficient extraction, uniqueness, and Laurent's theorem -/

section CompleteSpace

variable [CompleteSpace E]

namespace HasLaurentSeriesOnAnnulus

end HasLaurentSeriesOnAnnulus

/-- **Pointwise Laurent expansion on a closed annulus.** If `f` is continuous on the closed annulus
`Metric.closedBall c R \ Metric.ball c r` and complex-differentiable outside a countable set in the
open annulus, then at every `w ∈ Metric.ball c R` with `r < dist w c` and for every positive
integrating radius `ρ ∈ [r, R]`, the Laurent series with coefficients `circleLaurentCoeff f c ρ`
converges to `f w`. The condition `r < dist w c` is only required when `0 < r`: for `r ≤ 0`, `f` is
continuous on `Metric.closedBall c R`, `w` ranges over the whole disc `Metric.ball c R` (centre
included), and the series is the Taylor series of `f`. That case is Mathlib's Cauchy integral
formula on a disc,
`Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`. -/
theorem hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c w : ℂ} {r ρ R : ℝ} {s : Set ℂ}
    (hρ : 0 < ρ) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (hs : s.Countable)
    (hw : w ∈ ball c R) (hrw : 0 < r → r < dist w c)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    HasSum (fun n : ℤ => (w - c) ^ n • circleLaurentCoeff f c ρ n) (f w) := by
  have hrR : r ≤ R := hrρ.trans hρR
  -- Coefficients at `R` agree with those at `ρ`.
  have hcoeff_R : ∀ n : ℤ, circleLaurentCoeff f c R n = circleLaurentCoeff f c ρ n := fun n =>
    circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hρ hρR hs
      (hc.mono fun z hz => ⟨hz.1, fun h => hz.2 (ball_subset_ball hrρ h)⟩)
      (fun z hz => hd z ⟨⟨hz.1.1, fun h => hz.1.2 (closedBall_subset_closedBall hrρ h)⟩, hz.2⟩) n
  have hint_R : CircleIntegrable f c R :=
    (hc.mono (sphere_subset_closedBall_sdiff_ball hrR le_rfl)).circleIntegrable
      (hρ.trans_le hρR).le
  have hpos : HasSum (fun n : ℕ => (w - c) ^ (n : ℤ) • circleLaurentCoeff f c ρ (n : ℤ))
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) := by
    refine (hasSum_circleLaurentCoeff_natCast hint_R hw).congr_fun fun n => ?_
    rw [zpow_natCast, hcoeff_R]
  rcases lt_or_ge 0 r with hr | hr
  · -- The negative coefficients at `ρ` agree with those at `r`; apply the two-circle formula.
    have hcoeff_r : ∀ n : ℤ, circleLaurentCoeff f c ρ n = circleLaurentCoeff f c r n := fun n =>
      circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hr hrρ hs
        (hc.mono fun z hz => ⟨closedBall_subset_closedBall hρR hz.1, hz.2⟩)
        (fun z hz => hd z ⟨⟨ball_subset_ball hρR hz.1.1, hz.1.2⟩, hz.2⟩) n
    have hint_r : CircleIntegrable f c r :=
      (hc.mono (sphere_subset_closedBall_sdiff_ball le_rfl hrR)).circleIntegrable hr.le
    have hneg : HasSum
        (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((n : ℤ) + 1)))
        (-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)) := by
      refine (hasSum_circleLaurentCoeff_neg_add_one hr hint_r (hrw hr)).congr_fun fun n => ?_
      rw [hcoeff_r]
    have hcauchy :=
      two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
        hr.le hs ⟨hw, fun h => (hrw hr).not_ge (mem_closedBall.1 h)⟩ hc hd
    rw [smul_sub, sub_eq_add_neg] at hcauchy
    exact hcauchy ▸ hpos.of_nat_of_neg_add_one hneg
  · -- For `r ≤ 0`, `f` is continuous on the closed disc and the subsingleton `closedBall c r`
    -- joins the exceptional set: the negative coefficients vanish and the nonnegative part is
    -- Cauchy's integral formula on `C(c, R)`.
    rw [ball_eq_empty.2 hr, sdiff_empty] at hc
    have hs' : (closedBall c r ∪ s).Countable := (subsingleton_closedBall c hr).countable.union hs
    have hd' : ∀ z ∈ ball c R \ (closedBall c r ∪ s), DifferentiableAt ℂ f z := by
      simpa only [sdiff_sdiff] using hd
    have hneg : HasSum
        (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((n : ℤ) + 1)))
        0 := by
      refine hasSum_zero.congr_fun fun n => ?_
      rw [circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg hρ.le hs'
        (hc.mono (closedBall_subset_closedBall hρR))
        (fun z hz => hd' z ⟨ball_subset_ball hρR hz.1, hz.2⟩) (by omega), smul_zero]
    have hcauchy :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        hs' hw hc hd'
    rw [← add_zero (f w), ← hcauchy]
    exact hpos.of_nat_of_neg_add_one hneg

/-- **Laurent's theorem on an open concentric annulus (with countable exceptional set).**
Let `0 ≤ r` and `r < ρ` with `ENNReal.ofReal ρ < R` (allowing `r = 0` for punctured disks and
`R = ⊤` for exteriors of closed disks or `ℂ \ {c}`). If `f : ℂ → E` is continuous on the open
annulus `Metric.eball c R \ Metric.closedBall c r` and complex-differentiable outside a countable
set `s`, then `f` has the convergent Laurent series with coefficients `circleLaurentCoeff f c ρ`
throughout `Metric.eball c R \ Metric.closedBall c r`. -/
theorem hasLaurentSeriesOnAnnulus_of_differentiable_off_countable
    {f : ℂ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞} {s : Set ℂ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) (hs : s.Countable)
    (hc : ContinuousOn f (eball c R \ closedBall c r))
    (hd : ∀ z ∈ (eball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f c ρ) c r R where
  r_nonneg := hr
  r_lt := (ENNReal.ofReal_le_ofReal hrρ.le).trans_lt hρR
  hasSum {w} hw := by
    have hrw : r < dist w c := not_le.mp (mt mem_closedBall.mpr hw.2)
    let r' : ℝ := (r + min ρ (dist w c)) / 2
    have hrr' : r < r' := by
      have hmin : r < min ρ (dist w c) := lt_min hrρ hrw
      dsimp [r']; linarith
    have hr'ρ : r' ≤ ρ := by
      have hle : min ρ (dist w c) ≤ ρ := min_le_left _ _
      dsimp [r']; linarith
    have hr'w : r' < dist w c := by
      have hle : min ρ (dist w c) ≤ dist w c := min_le_right _ _
      dsimp [r']; linarith
    have hwR : ENNReal.ofReal (dist w c) < R := by simpa only [mem_eball, edist_dist] using hw.1
    obtain ⟨R', -, hR'_gt, hR'R⟩ := ENNReal.lt_iff_exists_real_btwn.1 (max_lt hρR hwR)
    have hρR' : ρ ≤ R' :=
      (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_left _ _).trans_lt hR'_gt)).1.le
    have hwR' : dist w c < R' :=
      (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_right _ _).trans_lt hR'_gt)).1
    have hsub : closedBall c R' \ ball c r' ⊆ eball c R \ closedBall c r :=
      closedBall_sdiff_ball_subset_eball_sdiff_closedBall hrr' hR'R
    exact hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
      (hr.trans_lt hrρ) hr'ρ hρR' hs hwR' (fun _ => hr'w) (hc.mono hsub)
      (fun z hz => hd z ⟨hsub ⟨ball_subset_closedBall hz.1.1,
        fun h => hz.1.2 (ball_subset_closedBall h)⟩, hz.2⟩)

/-- **Laurent's theorem on an open concentric annulus.** Every function `f : ℂ → E` into a complex
Banach space that is complex-differentiable on `Metric.eball c R \ Metric.closedBall c r` (`0 ≤ r`,
`r < ρ`, `ENNReal.ofReal ρ < R`) expands in a convergent Laurent series with coefficients
`circleLaurentCoeff f c ρ`. -/
theorem _root_.DifferentiableOn.hasLaurentSeriesOnAnnulus
    {f : ℂ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (eball c R \ closedBall c r))
    (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f c ρ) c r R := by
  have hopen : IsOpen (eball c R \ closedBall c r) := isOpen_eball.sdiff isClosed_closedBall
  exact hasLaurentSeriesOnAnnulus_of_differentiable_off_countable hr hrρ hρR countable_empty
    hf.continuousOn fun z hz => (hf z hz.1).differentiableAt (hopen.mem_nhds hz.1)

/-! ### Removable-singularity characterization on punctured disks -/

namespace HasLaurentSeriesOnAnnulus

end HasLaurentSeriesOnAnnulus

/-! ### Term-by-term differentiation of Laurent series -/

namespace HasLaurentSeriesOnAnnulus

end HasLaurentSeriesOnAnnulus

end CompleteSpace

end TauCeti
