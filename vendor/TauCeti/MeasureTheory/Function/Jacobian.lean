/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Jacobian.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Change of variables: pushforward bounds, `Lᵖ` bounds and affine invariance of set integrals

Let `f` be injective and differentiable on a null-measurable subset `s` of a finite-dimensional real
normed space with an additive Haar measure `μ`. Mathlib's change of variables formula
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` says that `f` pushes the measure
`|det f'| μ` on `s` forward to `μ` on `f '' s`. Mathlib states the corresponding lower-integral
formula on measurable sets only; it holds on null-measurable sets as well
(`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul₀`). If the Jacobian is bounded
below, `c ≤ |det f'|` on `s` with `c > 0`, then `f` pushes `μ` on `s` forward to at most `c⁻¹ μ`
on `f '' s` (`MeasureTheory.map_restrict_le_smul_restrict_image`).

For `f` differentiable on an open set `s` and mapping it into `t`, the same bound holds with the
Fréchet derivative `fderiv ℝ f` as Jacobian and `μ` on `t` in place of `μ` on `f '' s`
(`MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn`). If moreover `f` is injective
and its derivative is invertible on `s`, then almost-everywhere properties on `t` pull back along
`f` to almost-everywhere properties on `s` (`MeasureTheory.ae_restrict_comp_of_differentiableOn`).
They also pull back whenever `f` has a differentiable left inverse on `t`
(`MeasureTheory.ae_restrict_comp_of_leftInvOn`).
Conversely, if `f` is `μ`-almost everywhere measurable and admits a differentiable left inverse `g`
with `|det Dg| ≤ J` everywhere, then `μ.map f ≤ J • μ`
(`MeasureTheory.map_addHaar_le_smul_of_leftInverse`). More locally, without differentiability of
`f`, if `f` is almost everywhere measurable on `s` and maps `s` into an open set `t`, a
differentiable left inverse `g` on `t` still controls the pushforward of `μ` on `s` by an upper
bound on `|det Dg|` or on `‖Dg‖ ^ n` along `f '' s`
(`MeasureTheory.map_restrict_le_smul_restrict_of_leftInvOn`,
`MeasureTheory.map_restrict_le_smul_restrict_of_leftInvOn_of_norm_fderiv_le`).

A differentiable bijection `f` of the whole space pushes the measure with density `p` with respect
to `μ` forward to the measure with density `q` whenever `p = |det f'| * q ∘ f`
(`Differentiable.map_withDensity_eq_withDensity`). In particular, if `|det f'| = 1`, then `f`
preserves `μ` (`Differentiable.measurePreserving_of_abs_det_fderiv_eq_one`).

Such a pushforward bound `μ.map f ≤ C • ν` gives the `eLpNorm` estimate for precomposition with
`f` (`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`). For a change of variables no upper bound on
the Jacobian is needed, but a Jacobian that may vanish gives no such bound. On a measurable set `s`
inside an open set where `f` is differentiable, with `f` injective on `s` and given constants
`c ≤ |det Df|` and `‖Df‖ ≤ L` on `s`, this bounds the `Lᵖ(s)` norms of `u ∘ f` and of the
transformed derivative `x ↦ D (f x) ∘ Df x` by those of `u` and `D` on `f '' s`
(`MeasureTheory.eLpNorm_comp_restrict_le`, `MeasureTheory.eLpNorm_comp_fderiv_restrict_le`).
Such constants exist on every compact set on which a `C¹` map has invertible derivative
(`MeasureTheory.exists_det_bounds_of_isCompact`). Injectivity is not needed on a compact set: by
the inverse function theorem the map is injective near each of its points, and `Lᵖ` membership on
finitely many such pieces gives it on the whole set
(`MeasureTheory.memLp_restrict_of_forall_injOn`). So precomposition with a map that is `C¹` with
invertible derivative on a compact set maps `Lᵖ` of its image into `Lᵖ` of the set
(`MeasureTheory.MemLp.comp_restrict_of_isCompact`), and on an open set it preserves local
integrability (`MeasureTheory.LocallyIntegrableOn.comp_contDiffOn_diffeo`). The map need not be
injective, as `z ↦ z²` on `ℂ ∖ {0}` is not. For a bijection `φ`, a bound
`‖Dφ⁻¹‖ ≤ A` on the derivative of its inverse gives the Jacobian lower bound `A^{-n} ≤ |det Dφ|`
everywhere, in dimension `n` (`Equiv.inv_pow_le_abs_det_fderiv`).

A continuous affine map `T` carrying a set `s` of finite measure onto itself preserves
integrals over `s`. When `s` is not null, the linear part of `T` has determinant `±1`, because the
image of `s` has `|det|` times the measure of `s`, so the change of variables formula has no
Jacobian factor
(`ContinuousAffineMap.setIntegral_comp_of_image_eq`). This is how a symmetry of a polytope, such as
a permutation of the vertices of a simplex, acts on integrals over it.

## Main declarations

* `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul₀`: the change of variables
  formula for lower integrals on a null-measurable set.
* `MeasureTheory.lintegral_image_ofReal_le_of_abs_det_mul_le`: a pointwise bound
  `|det f'| * F ∘ f ≤ G` on `s` bounds the lower integral of `F` over `f '' s` by that of `G`
  over `s`.
* `MeasureTheory.setIntegral_le_sum_setIntegral_add_setIntegral_of_subset_union_iUnion_image`:
  the integral of `F` over a set covered by a remainder `K` and the images of finitely many charts
  is bounded by the integrals of the pointwise bounds on `K` and on the charts' domains.
* `MeasureTheory.map_restrict_le_smul_restrict_image`: the pushforward of `μ` on `s` is at most
  `c⁻¹ μ` on `f '' s`.
* `MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn`: the same for `f`
  differentiable on an open set `s` and mapping it into `t`, with `μ` on `t` as the target.
* `MeasureTheory.map_addHaar_le_smul_of_leftInverse`: the pushforward `μ.map f` is at most `J • μ`
  when `f` admits a differentiable left inverse `g` with `|det (fderiv ℝ g)| ≤ J`.
* `Differentiable.map_withDensity_eq_withDensity`: a differentiable bijection `f` pushes the
  measure with density `p` to the measure with density `q` when `p = |det f'| * q ∘ f`.
* `Differentiable.measurePreserving_of_abs_det_fderiv_eq_one`: a differentiable bijection with
  Jacobian determinant `± 1` preserves `μ`.
* `MeasureTheory.map_restrict_le_smul_restrict_of_leftInvOn`,
  `MeasureTheory.map_restrict_le_smul_restrict_of_leftInvOn_of_norm_fderiv_le`: pushforward bounds
  on `s` for an almost-everywhere measurable `f` from a differentiable left inverse `g` on an open
  set `t`, without differentiability of `f`.
* `MeasureTheory.ae_restrict_comp_of_differentiableOn`: almost-everywhere properties pull back
  along a map that is injective with invertible derivative on an open set.
* `MeasureTheory.exists_det_bounds_of_isCompact`: Jacobian and derivative bounds on a compact
  set.
* `MeasureTheory.memLp_restrict_of_forall_injOn`: `Lᵖ` membership on a compact set from its
  measurable pieces on which a `C¹` map with invertible derivative is injective.
* `MeasureTheory.eLpNorm_comp_restrict_le`, `MeasureTheory.eLpNorm_comp_fderiv_restrict_le`: the
  `Lᵖ` bounds for precomposition on a measurable set, given such constants.
* `MeasureTheory.MemLp.comp_restrict_of_isCompact`,
  `MeasureTheory.MemLp.comp_fderiv_restrict_of_isCompact`: precomposition on a compact set, with
  no injectivity assumption.
* `MeasureTheory.LocallyIntegrableOn.comp_contDiffOn_diffeo`,
  `MeasureTheory.LocallyIntegrableOn.comp_fderiv_contDiffOn_diffeo`: local integrability is
  preserved, again with no injectivity assumption.
* `ContinuousAffineMap.setIntegral_comp_of_image_eq`: integrals over `s` are invariant under a
  continuous affine map carrying `s` onto itself, when `s` has finite measure.
* `Equiv.inv_pow_le_abs_det_fderiv`: if `‖Dφ⁻¹(φ x)‖ ≤ L`, then `|det Dφ(x)| ≥ L^{-n}` in
  dimension `n`.
* `Equiv.inv_max_one_pow_le_abs_det_fderiv`: if `‖Dφ⁻¹‖ ≤ L` everywhere, then
  `|det Dφ| ≥ (max 1 L)^{-n}` everywhere.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Ω s t : Set E} {f : E → E} {f' : E → E →L[ℝ] E} {c : ℝ}

/-- **Pushforward bound from a Jacobian lower bound.** If `f` is injective and differentiable on
a null-measurable set `s`, and `c ≤ |det f'|` on `s` with `c > 0`, then `f` pushes `μ` restricted to
`s` forward to at most `c⁻¹` times `μ` restricted to `f '' s`. -/
theorem map_restrict_le_smul_restrict_image (hs : NullMeasurableSet s μ)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(f' x).det|) :
    (μ.restrict s).map f ≤ (ENNReal.ofReal c)⁻¹ • μ.restrict (f '' s) := by
  have hfm : AEMeasurable f (μ.restrict s) :=
    ContinuousOn.aemeasurable₀ (fun x hx ↦ (hf' x hx).continuousWithinAt) hs
  have hWm := hfm.mono_ac (withDensity_absolutelyContinuous _ fun x ↦ ENNReal.ofReal |(f' x).det|)
  -- Mathlib's change of variables: `f` pushes `|det f'| μ` on `s` forward to `μ` on `f '' s`.
  rw [← map_withDensity_abs_det_fderiv_eq_addHaar μ hs hf' hf, ← Measure.map_smul _ hWm]
  -- It remains to compare `μ` on `s` with `c⁻¹ |det f'| μ` on `s`.
  refine Measure.map_mono_of_aemeasurable (Measure.le_iff.2 fun t ht ↦ ?_) (hWm.smul_measure _)
  rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ ht,
    ← ENNReal.mul_le_iff_le_inv (by simpa using hc) ENNReal.ofReal_ne_top, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_of_ae (ae_restrict_mem₀ hs)).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (hdet x hx))

/-- **Pushforward bound on a subset of an open set of differentiability.** If `f` is
differentiable on an open set `Ω`, injective on a measurable set `s ⊆ Ω`, and
`c ≤ |det (fderiv ℝ f x)|` on `s` with `c > 0`, then `f` pushes `μ` restricted to `s` forward to
at most `c⁻¹` times `μ` restricted to `f '' s`. -/
theorem map_restrict_le_smul_restrict_image_of_differentiableOn (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℝ f Ω) (hinj : InjOn f s) (hsΩ : s ⊆ Ω) (hs : MeasurableSet s)
    (hc : 0 < c) (hdet : ∀ x ∈ s, c ≤ |(fderiv ℝ f x).det|) :
    (μ.restrict s).map f ≤ (ENNReal.ofReal c)⁻¹ • μ.restrict (f '' s) :=
  map_restrict_le_smul_restrict_image μ hs.nullMeasurableSet (fun x hx =>
    ((hf x (hsΩ hx)).differentiableAt (hΩ.mem_nhds (hsΩ hx))).hasFDerivAt.hasFDerivWithinAt)
    hinj hc hdet

/-! ### Jacobian bounds on compact sets and `Lᵖ` bounds for precomposition -/

section Precomposition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [NormedAddCommGroup F]
  {f : E → E} {Ω s K U V : Set E} {c L : ℝ} {p : ℝ≥0∞}

variable [μ.IsAddHaarMeasure]

/-- **`Lᵖ` bound for precomposition on a measurable set.** Under the hypotheses of
`MeasureTheory.map_restrict_le_smul_restrict_image_of_differentiableOn`,
`‖u ∘ f‖_{Lᵖ(s)} ≤ c^(-1/p) ‖u‖_{Lᵖ(f s)}`. -/
theorem eLpNorm_comp_restrict_le (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω)
    (hinj : InjOn f s) (hsΩ : s ⊆ Ω) (hs : MeasurableSet s) (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(fderiv ℝ f x).det|) (u : E → F) :
    eLpNorm (fun x => u (f x)) p (μ.restrict s) ≤
      (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm u p (μ.restrict (f '' s)) :=
  eLpNorm_comp_le_of_map_le_smul ((hf.continuousOn.mono hsΩ).aemeasurable hs)
    (map_restrict_le_smul_restrict_image_of_differentiableOn μ hΩ hf hinj hsΩ hs hc hdet) p

/-- Precomposition with `f` maps `Lᵖ(f s)` into `Lᵖ(s)` under the hypotheses of
`MeasureTheory.eLpNorm_comp_restrict_le`. -/
theorem MemLp.comp_restrict_of_le_abs_det {u : E → F} (hu : MemLp u p (μ.restrict (f '' s)))
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω) (hinj : InjOn f s) (hsΩ : s ⊆ Ω)
    (hs : MeasurableSet s) (hc : 0 < c) (hdet : ∀ x ∈ s, c ≤ |(fderiv ℝ f x).det|) :
    MemLp (fun x => u (f x)) p (μ.restrict s) := by
  have h : MemLp u p ((μ.restrict s).map f) :=
    hu.of_measure_le_smul (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
      (map_restrict_le_smul_restrict_image_of_differentiableOn μ hΩ hf hinj hsΩ hs hc hdet)
  exact (memLp_map_measure_iff h.aestronglyMeasurable
    ((hf.continuousOn.mono hsΩ).aemeasurable hs)).1 h

variable [NormedSpace ℝ F]

end Precomposition

end MeasureTheory

namespace ContinuousAffineMap

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}

/-- **Integrals over a set are invariant under an affine self-map of it.** If a continuous affine
map `T` carries a set `s` of finite measure onto itself, then
`∫ x in s, g (T x) ∂μ = ∫ x in s, g x ∂μ` for every `g`. -/
theorem setIntegral_comp_of_image_eq (T : E →ᴬ[ℝ] E) (hμ : μ s ≠ ∞)
    (hT : T '' s = s) (g : E → F) :
    ∫ x in s, g (T x) ∂μ = ∫ x in s, g x ∂μ := by
  -- On a null set both integrals vanish.
  by_cases h₀ : μ s = 0
  · simp [Measure.restrict_eq_zero.2 h₀]
  have hd : ∀ x ∈ s, HasFDerivWithinAt T T.contLinear s x := fun _ _ ↦ T.hasFDerivWithinAt
  -- A singular linear part would collapse `s` to a null set.
  have hdet : T.contLinear.det ≠ 0 := fun h ↦
    h₀ (hT ▸ addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hd fun _ _ ↦ h)
  have hinj : Function.Injective T := T.toAffineMap.linear_injective_iff.1
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.isUnit)).1
  have hT0 : (T : E → E) = (fun y ↦ y + T 0) ∘ T.contLinear := T.decomp
  -- Comparing the measures of `s` and of its image `T '' s = s` forces `|det| = 1`.
  have habs : |T.contLinear.det| = 1 := by
    have h : μ (T '' s) = ENNReal.ofReal |T.contLinear.det| * μ s := by
      rw [hT0, Set.image_comp, Set.image_add_right, measure_preimage_add_right]
      exact Measure.addHaar_image_continuousLinearMap μ _ s
    rw [hT] at h
    exact ENNReal.ofReal_eq_one.1 ((ENNReal.mul_eq_right h₀ hμ).1 h.symm)
  -- Hence `T` preserves `μ`, and it is a measurable embedding.
  have hmp := (measurePreserving_iff_abs_det_eq_one μ T).2 habs
  have hpre : T ⁻¹' s = s := by simpa [hT] using hinj.preimage_image s
  rw [← hmp.setIntegral_preimage_emb (T.continuous.measurableEmbedding hinj) g s, hpre]

end ContinuousAffineMap

/-- **A lower bound for the Jacobian determinant.** If a bijection `φ` of a real normed space is
differentiable at `x`, its inverse is differentiable at `φ x`, and `‖Dφ⁻¹(φ x)‖ ≤ L`, then
`|det Dφ(x)| ≥ L^{-n}` in dimension `n`. -/
theorem Equiv.inv_pow_le_abs_det_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E ≃ E) {x : E} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ φ.symm (φ x)) {L : ℝ} (hL : ‖fderiv ℝ φ.symm (φ x)‖ ≤ L) :
    (L ^ Module.finrank ℝ E)⁻¹ ≤ |(fderiv ℝ φ x).det| := by
  have h := φ.det_fderiv_symm_mul_det_fderiv (y := φ x) (by rwa [φ.symm_apply_apply]) hψ
  rw [φ.symm_apply_apply] at h
  have hle : |(fderiv ℝ φ.symm (φ x)).det| ≤ L ^ Module.finrank ℝ E :=
    ((Real.norm_eq_abs _).ge.trans (ContinuousLinearMap.norm_det_le_opNorm_pow _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hL _)
  have hpos : 0 < |(fderiv ℝ φ.symm (φ x)).det| := abs_pos.2 (left_ne_zero_of_mul_eq_one h)
  rw [eq_inv_of_mul_eq_one_left (by rw [← abs_mul, mul_comm, h, abs_one] :
    |(fderiv ℝ φ x).det| * |(fderiv ℝ φ.symm (φ x)).det| = 1)]
  exact inv_anti₀ hpos hle
