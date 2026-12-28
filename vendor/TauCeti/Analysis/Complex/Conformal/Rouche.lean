/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Conformal/Rouche.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Analytic.ZeroCount
public import TauCeti.Analysis.Contour.Argument.Divisor
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Rouché's theorem

If `f` and `g` are holomorphic on a closed disc and `‖f - g‖ < ‖f‖ + ‖g‖` everywhere on the
bounding circle, then `f` and `g` have the same number of zeros inside, counted with multiplicity.
This *symmetric* hypothesis — Estermann's form of Rouché's theorem — is the one proved here; the
familiar asymmetric hypothesis `‖f - g‖ < ‖f‖` implies it, so the classical statement is a
corollary.

The proof is the classical argument-principle one. On the circle the hypothesis forces both `f ≠ 0`
and `g ≠ 0`, so the quotient `h = g / f` is defined and nonzero there; moreover `h` avoids the
closed ray `(-∞, 0]`, since at a nonpositive real value `t` of `h` the hypothesis would read
`(1 - t)‖f‖ < (1 - t)‖f‖`. Avoiding that ray is exactly membership in `Complex.slitPlane`, where
`Complex.log` is holomorphic — so `Complex.log ∘ h` is a primitive of `logDeriv h` at every point
of the circle and `∮ logDeriv h = 0` by
`circleIntegral.integral_eq_zero_of_hasDerivWithinAt`. Splitting `logDeriv h` as
`logDeriv g - logDeriv f` (`logDeriv_div`, valid pointwise on the circle since neither function
vanishes there) turns that into `∮ logDeriv g = ∮ logDeriv f`, and the argument principle
(`TauCeti.Contour.argumentPrinciple_divisor`) converts each side into a sum of zero orders.

It is the passage to the slit plane, rather than to the disc `ball 1 1`, that buys the symmetric
hypothesis: `‖h - 1‖ < 1` says `h` lies in a disc that happens to miss the ray, whereas
`‖1 - h‖ < 1 + ‖h‖` says precisely that `h` misses the ray, and nothing more.

Note that the primitive is only ever needed *on the circle*: the lemma consuming it asks for a
`HasDerivWithinAt` there, not on a neighbourhood of the disc. That is what keeps the proof free of
any simply-connectedness or branch-construction machinery — `h` may well have zeros and poles
inside the disc, and indeed the theorem is about exactly those.

The count is expressed with Mathlib's `analyticOrderNatAt`, summed over the open disc. Care is
needed about infinite order: `analyticOrderNatAt` sends a locally identically-zero function to `0`,
and such a point is likewise absent from the support of `MeromorphicOn.divisor`, so in general the
divisor support is the set of zeros *of finite order* rather than the zero set outright. Under the
Rouché hypotheses that distinction is vacuous: the hypothesis forces `f` to be zero-free on the
circle, and `closedBall c R` is convex hence preconnected, so
`MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected` propagates finite order from a boundary
point to the whole disc — neither `f` nor `g` vanishes identically near any point of it.

The circle is not essential to the argument, only convenient: the second half of the file replays
it along a closed absolutely continuous curve that is null-homologous in an open set carrying both
functions, weighting each zero by the winding number of the curve about it — and there the
functions may be meromorphic, the preserved quantity becoming zeros minus poles. The homological
argument principle `TauCeti.Contour.argumentPrinciple_nullHomologous` replaces the circle one, and
the vanishing of the slit-plane integral along such a curve is
`AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_zero_of_mem_slitPlane`.

That equality of logarithmic-derivative integrals also has a purely geometric reading, obtained by
running it through `AbsolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv`: the
two *image* curves `f ∘ γ` and `g ∘ γ` wind equally often about the origin. That is the classical
"dog on a leash" form, and it is stronger than the counting statement, needing only analyticity at
each point of the curve — no single ambient open set, no finite `S`, no null-homology — because the
vanishing of the slit-plane integral already holds there.

That same observation is what makes the count *detect* zeros rather than merely count them:
`AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`, from
`TauCeti.Analysis.Analytic.ZeroCount`, says the count vanishes exactly when the function has no
zero in the open disc, so Rouché transfers the *existence* of a zero from one function to the
other. That transfer, not the numerical equality, is how Rouché is normally used.

## Main results

* `TauCeti.rouche_symm` — the symmetric (Estermann) form: if `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on
  `sphere c R`, then `f` and `g` have equal zero counts in `ball c R`.
* `TauCeti.rouche` — if `‖f z - g z‖ < ‖f z‖` on `sphere c R`, then `f` and `g` have equal zero
  counts in `ball c R`, each counted with multiplicity.
* `TauCeti.rouche_add` — the classical additive phrasing: if `‖g z‖ < ‖f z‖` on `sphere c R`, then
  `f` and `f + g` have equal zero counts in `ball c R`.
* `TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero` — the witness those
  transfers need: a function that is zero-free on the bounding circle does not vanish identically
  on the closed disc.
* `TauCeti.rouche_symm_exists_eq_zero_iff`, `TauCeti.rouche_exists_eq_zero_iff`,
  `TauCeti.rouche_add_exists_eq_zero_iff` — under the respective hypotheses, `f` has a zero in
  `ball c R` if and only if the function compared to it does.
* `TauCeti.rouche_symm_existsUnique_eq_zero_and_deriv_ne_zero_iff`,
  `TauCeti.rouche_existsUnique_eq_zero_and_deriv_ne_zero_iff`,
  `TauCeti.rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff` — under the respective
  hypotheses, `f` has a unique zero in `ball c R` and a nonvanishing derivative there if and only
  if the function compared to it does.
* `TauCeti.rouche_symm_nullHomologous` — the homology form, for meromorphic `f` and `g`: if
  `‖f - g‖ < ‖f‖ + ‖g‖` along a closed absolutely continuous curve that is null-homologous in an
  open set carrying both functions and avoids their exceptional points, the enclosed zeros minus
  poles agree, counted by multiplicity *and* by the winding number of the curve about them.
* `TauCeti.rouche_symm_nullHomologous_of_analyticOnNhd`, `TauCeti.rouche_nullHomologous`,
  `TauCeti.rouche_add_nullHomologous` — its holomorphic specialization in the same three
  phrasings as the disc statements.
* `AbsolutelyContinuousOnInterval.rouche_symm_windingNumber_comp`,
  `AbsolutelyContinuousOnInterval.rouche_windingNumber_comp`,
  `AbsolutelyContinuousOnInterval.rouche_add_windingNumber_comp` — the "dog on a leash" form, in
  the same three phrasings: under the symmetric, the classical, respectively the additive
  hypothesis along the curve, the image curves wind equally often about the origin.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 4.
* S. Lang, *Complex Analysis* (GTM 103), Ch. VI.
-/

public section

open Complex Metric

namespace TauCeti

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- The symmetric Rouché hypothesis forces `f` to be zero-free: at a zero of `f` it would read
`‖g z‖ < ‖g z‖`. -/
private lemma ne_zero_left {z : ℂ} (h : ‖f z - g z‖ < ‖f z‖ + ‖g z‖) : f z ≠ 0 := by
  intro h0
  rw [h0] at h
  simp only [zero_sub, norm_neg, norm_zero, zero_add] at h
  exact lt_irrefl _ h

/-- The symmetric Rouché hypothesis forces `g` to be zero-free too: at a zero of `g` it would read
`‖f z‖ < ‖f z‖`. -/
private lemma ne_zero_right {z : ℂ} (h : ‖f z - g z‖ < ‖f z‖ + ‖g z‖) : g z ≠ 0 := by
  intro h0
  rw [h0] at h
  simp only [sub_zero, norm_zero, add_zero] at h
  exact lt_irrefl _ h

/-- A holomorphic function has meromorphic order `0` exactly where it does not vanish. This is the
form the argument principle's circle hypothesis takes. -/
private lemma order_eq_zero (hf : AnalyticOnNhd ℂ f (closedBall c R)) {z : ℂ}
    (hz : z ∈ closedBall c R) (hne : f z ≠ 0) : meromorphicOrderAt f z = 0 := by
  rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.2 hne]
  rfl

/-- The logarithmic derivative of a function holomorphic and zero-free on a circle is continuous
there, hence circle-integrable. -/
private lemma circleIntegrable_logDeriv (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hne : ∀ z ∈ sphere c R, f z ≠ 0) : CircleIntegrable (logDeriv f) c R := by
  refine ContinuousOn.circleIntegrable hR ?_
  have hsub : sphere c R ⊆ closedBall c R := sphere_subset_closedBall
  have hd : ContinuousOn (deriv f) (sphere c R) := (hf.deriv.continuousOn).mono hsub
  have hc : ContinuousOn f (sphere c R) := (hf.continuousOn).mono hsub
  exact hd.div hc hne

/-- The contour integral of `logDeriv (g / f)` around the circle vanishes: the hypothesis confines
`g / f` to the slit plane there, where `Complex.log` supplies a primitive. -/
private lemma circleIntegral_logDeriv_div_eq_zero (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∮ z in C(c, R), logDeriv (fun w => g w / f w) z) = 0 := by
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun w => Complex.log (g w / f w)) hR.le (fun z hz => ?_)
  have hzc : z ∈ closedBall c R := sphere_subset_closedBall hz
  have hlt := hs z hz
  have hfz : f z ≠ 0 := ne_zero_left hlt
  have hslit : g z / f z ∈ slitPlane := div_mem_slitPlane_of_norm_sub_lt_add hlt
  have hf' : HasDerivAt f (deriv f z) z := (hf z hzc).differentiableAt.hasDerivAt
  have hg' : HasDerivAt g (deriv g z) z := (hg z hzc).differentiableAt.hasDerivAt
  have hq : HasDerivAt (fun w => g w / f w)
      ((deriv g z * f z - g z * deriv f z) / f z ^ 2) z := hg'.div hf' hfz
  have hcomp := (Complex.hasDerivAt_log hslit).comp z hq
  have hval : logDeriv (fun w => g w / f w) z
      = (g z / f z)⁻¹ * ((deriv g z * f z - g z * deriv f z) / f z ^ 2) := by
    rw [logDeriv_apply, hq.deriv]
    field_simp
  rw [hval]
  exact hcomp.hasDerivWithinAt

/-- The count produced by the argument principle, in the vocabulary of orders of vanishing: the
finitely supported sum of the divisor equals the cast of the finitely supported sum of
`analyticOrderNatAt` over the open disc. Both sides assign `0` at a point of infinite order, so
this counts zeros of finite order; the caller supplies the hypotheses that exclude the other
kind. -/
private lemma finsum_divisor_cast {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (closedBall c R)) :
    (∑ᶠ z, ((MeromorphicOn.divisor h (ball c R) z : ℤ) : ℂ))
      = ((∑ᶠ z ∈ ball c R, analyticOrderNatAt h z : ℕ) : ℂ) := by
  classical
  set S := (MeromorphicOn.divisor_ball_support_finite hh.meromorphicOn).toFinset with hS
  have hsub : (S : Set ℂ) ⊆ ball c R := fun z hz =>
    (MeromorphicOn.divisor h (ball c R)).supportWithinDomain
      (by simpa [hS, Set.Finite.mem_toFinset] using hz)
  have h1 : (∑ᶠ z, ((MeromorphicOn.divisor h (ball c R) z : ℤ) : ℂ))
      = ∑ z ∈ S, ((MeromorphicOn.divisor h (ball c R) z : ℤ) : ℂ) := by
    refine finsum_eq_finsetSum_of_support_subset _ (fun z hz => ?_)
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hz
    simpa [hS, Set.Finite.mem_toFinset] using hz
  have h2 : (∑ᶠ z ∈ ball c R, analyticOrderNatAt h z)
      = ∑ z ∈ S, analyticOrderNatAt h z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz => ?_) hsub
    obtain ⟨hzb, hzs⟩ := hz
    simp only [Function.mem_support, ne_eq] at hzs
    have hd : MeromorphicOn.divisor h (ball c R) z ≠ 0 := by
      rw [(hh.mono ball_subset_closedBall).meromorphicOn.divisor_eq_analyticOrderNatAt
        (hh _ (ball_subset_closedBall hzb)) hzb]
      exact_mod_cast hzs
    simpa [hS, Set.Finite.mem_toFinset] using hd
  rw [h1, h2]
  push_cast
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hzb' := hsub (by simpa [hS] using hz)
  rw [(hh.mono ball_subset_closedBall).meromorphicOn.divisor_eq_analyticOrderNatAt
    (hh _ (ball_subset_closedBall hzb')) hzb']
  push_cast
  ring

/-- **Rouché's theorem, symmetric form** (Estermann). If `f` and `g` are holomorphic on the closed
disc `closedBall c R` and `‖f z - g z‖ < ‖f z‖ + ‖g z‖` at every point `z` of the bounding circle,
then `f` and `g` have the same number of zeros in `ball c R`, each counted with multiplicity. The
hypothesis forces both functions to be zero-free on the circle, hence of finite order throughout
the disc, so every zero is genuinely counted.

The hypothesis is the strict form of the triangle inequality `‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖`, so it
says exactly that `f z` and `g z` never point in *opposite* directions on the circle. It is
symmetric in `f` and `g` and strictly weaker than the classical `‖f z - g z‖ < ‖f z‖` of
`TauCeti.rouche`.

The counts are the canonical finitely supported sums `∑ᶠ z ∈ ball c R, analyticOrderNatAt · z`;
no finiteness witness appears in the statement. -/
theorem rouche_symm
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z)
      = ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have hnef : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz => ne_zero_left (hs z hz)
  have hneg : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz => ne_zero_right (hs z hz)
  have hsplit : (∮ z in C(c, R), logDeriv g z) = (∮ z in C(c, R), logDeriv f z) := by
    have heq : Set.EqOn (logDeriv (fun w => g w / f w))
        (fun z => logDeriv g z - logDeriv f z) (sphere c R) := by
      intro z hz
      exact logDeriv_div z (hneg z hz) (hnef z hz)
        (hg z (sphere_subset_closedBall hz)).differentiableAt
        (hf z (sphere_subset_closedBall hz)).differentiableAt
    have h0 := circleIntegral_logDeriv_div_eq_zero hR hf hg hs
    rw [circleIntegral.integral_congr hR.le heq,
      circleIntegral.integral_sub (circleIntegrable_logDeriv hR.le hg hneg)
        (circleIntegrable_logDeriv hR.le hf hnef)] at h0
    linear_combination h0
  rw [TauCeti.Contour.argumentPrinciple_divisor hR.le hg.meromorphicOn
        (fun z hz => order_eq_zero hg (sphere_subset_closedBall hz) (hneg z hz)),
    TauCeti.Contour.argumentPrinciple_divisor hR.le hf.meromorphicOn
        (fun z hz => order_eq_zero hf (sphere_subset_closedBall hz) (hnef z hz))] at hsplit
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum := mul_left_cancel₀ hpi hsplit
  rw [finsum_divisor_cast hg, finsum_divisor_cast hf] at hsum
  exact_mod_cast hsum.symm

/-- **Rouché's theorem** for a disc, classical form. If `f` and `g` are holomorphic on the closed
disc `closedBall c R` and `‖f z - g z‖ < ‖f z‖` at every point `z` of the bounding circle, then `f`
and `g` have the same number of zeros in `ball c R`, each counted with multiplicity.

This is the special case of `TauCeti.rouche_symm` obtained by discarding the nonnegative summand
`‖g z‖` from the symmetric hypothesis. -/
theorem rouche
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z)
      = ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z :=
  rouche_symm hf hg fun z hz => (hs z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))

/-!
## Detecting zeros

Rouché is usually applied not to compare two counts but to transfer the *existence* of a zero. The
bridge is `AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`: the count vanishes exactly
when there is no zero, provided the function is nonzero somewhere on the closed disc. The Rouché
hypothesis supplies that witness on the bounding circle.
-/

/-!
## Rouché's theorem for a null-homologous cycle

The disc statements above compare the zeros enclosed by a *circle*. The homology forms below
replace the circle by a closed absolutely continuous curve `γ`, null-homologous in an open set
`U` carrying both functions: they compare the winding-weighted counts `∑_{z ∈ S} n_z(γ) · ord z`
over a finite set `S` carrying the exceptional points. That is the form Rouché takes on a domain
that is not a disc, and the form in which the multiplicity of enclosure is visible.

At this generality the functions may be *meromorphic*, exactly as in the argument principle the
proof runs through: the quantity that is preserved is then zeros minus poles, each counted with
multiplicity and with winding number. `TauCeti.rouche_symm_nullHomologous` is that statement, with
the orders supplied by the caller; `TauCeti.rouche_symm_nullHomologous_of_analyticOnNhd` is the
holomorphic specialization, whose orders are read off by `analyticOrderNatAt`.

The proof is the disc one, run through `TauCeti.Contour.argumentPrinciple_nullHomologous` instead
of the circle argument principle. What changes is the vanishing step. On a circle the integral of
`logDeriv (g / f)` was killed by `circleIntegral.integral_eq_zero_of_hasDerivWithinAt`; an
absolutely continuous curve is differentiable only almost everywhere, and there the step is the
fundamental theorem of calculus along an absolutely continuous contour. That step is contour
theory rather than Rouché, and lives in `TauCeti.Analysis.Contour.LogDerivFTC` as
`AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_zero_of_mem_slitPlane`. The
geometry is unchanged: the symmetric hypothesis confines `g / f` to `Complex.slitPlane`, where the
principal `Complex.log` is a single-valued primitive of the logarithmic derivative, so the integral
is an endpoint difference and the curve is closed.

The two are stated and proved separately because their interfaces differ, not because the disc case
is out of reach from here. It *is* reachable: analyticity on a neighbourhood of `closedBall c R`
gives, by compactness, analyticity on a slightly larger open ball `U`, in which every closed curve
is null-homologous; the zeros in `closedBall c R` are finite in number, so they can be collected
into an `S`; and the winding number of the bounding circle is `1` at each of them. What that route
costs is exactly that bookkeeping — producing `S`, evaluating the winding numbers, and converting
the resulting weighted `Finset` sum back into the `∑ᶠ` count of `TauCeti.rouche_symm`, which ranges
over the whole open disc with no finiteness hypothesis. In the other direction there is no route at
all: on a general open set the zeros may accumulate at the boundary, so no finite `S` exists and
the cycle form has nothing to say.

Unlike on a circle there is no zero-*detection* corollary here, and that is not an omission: what
fails for a general cycle is the *equivalence*, not detection outright. With winding numbers of
both signs the weighted counts can cancel, so a vanishing count no longer means the function is
zero-free — `AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`, which the disc forms use,
has no cycle analogue. The converse direction survives and needs no corollary: if the weighted
count of `f` is nonzero then by the theorem so is that of `g`, so some `z ∈ S` has nonzero winding
number and `analyticOrderNatAt g z ≠ 0`; null-homology places such a `z` in `U`, where a nonzero
order means `g z = 0`. It is the `iff` that requires a sign hypothesis on the cycle, which the disc
case supplies by winding once.
-/

section Cycle

open MeasureTheory

open scoped Interval

variable {U : Set ℂ} {S : Finset ℂ} {γ : ℝ → ℂ} {a b : ℝ}

end Cycle

end TauCeti
