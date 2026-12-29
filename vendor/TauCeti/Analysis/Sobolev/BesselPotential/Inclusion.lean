/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Inclusion.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# The inclusion `H^{s,p} ⊆ H^{r,p}` of Bessel-potential spaces

For real orders `r ≤ s`, `1 ≤ p ≤ ∞` and a complex Banach space `G`, every tempered distribution
in Mathlib's Bessel-potential space `H^{s,p}(E, G)` lies in `H^{r,p}(E, G)`
(`TemperedDistribution.MemSobolev.of_le`, through the Besov spaces). This file bundles that
inclusion as a continuous linear map `BesselPotentialSpace.inclusion : H^{s,p}(E, G) →L[ℂ]
H^{r,p}(E, G)`, which keeps the underlying tempered distribution.

Its continuity comes from the closed graph theorem rather than from a norm computation: every
`H^{s,p}` embeds continuously in the tempered distributions
(`BesselPotentialSpace.continuous_toDistr`), so a linear map into `H^{s,p}` from a Banach space is
continuous as soon as its composite with this embedding is
(`BesselPotentialSpace.continuous_of_continuous_toDistr`). The same argument restricts every
continuous linear operator `A` on tempered distributions that maps `H^{s,p}(E, G)` into
`H^{r,q}(E, G')` to a bounded operator between these spaces (`BesselPotentialSpace.mapCLM`), for
any two exponents `p` and `q`; the inclusion is the restriction of the identity. Taking `r = 0`
gives the continuous inclusion `H^{s,p}(E, G) ⊆ H^{0,p}(E, G) = Lᵖ(E, G)` for `0 ≤ s`.

The inclusion does not increase norms, for every `1 ≤ p ≤ ∞`
(`BesselPotentialSpace.norm_inclusion_apply_le`). It sends `J^s u` to `J^r u = J^{-(s - r)} J^s u`,
and for `δ > 0` the Bessel potential `J^{-δ}` is convolution with the Bessel kernel `G_δ`
(`TauCeti.besselKernel`; `BesselPotentialSpace.coeFn_toLp_inclusion_ae_eq_convolution`). Since
`G_δ` is nonnegative with mass one, Young's inequality makes `J^{-δ}` a contraction of `Lᵖ`
(`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`). Convolution with `G_δ`
also preserves integrals, so for `f ∈ L¹` the `L¹` norm of `J^{-δ} f` lies between `‖∫ f‖` and
`‖f‖₁` (`BesselPotentialSpace.norm_integral_le_norm_inclusion_ofLp`); the two agree when
`‖∫ f‖ = ‖f‖₁`, for instance for nonnegative `f`
(`BesselPotentialSpace.norm_inclusion_ofLp_of_norm_integral_eq`).

For `p = 2` and a complex Hilbert space `F`, Plancherel's theorem computes these norms on the
Fourier side: the `H^s` norm of `u` is the `L²` norm of `⟨ξ⟩ ^ s 𝓕 u`
(`BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq`), where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`,
and `⟨ξ⟩ ^ r 𝓕 u = ⟨ξ⟩ ^ (r - s) ⟨ξ⟩ ^ s 𝓕 u`. The same computation bounds every Fourier
multiplier `H^s → H^r` whose symbol `g` satisfies `‖g ξ‖ ⟨ξ⟩ ^ r ≤ C ⟨ξ⟩ ^ s`
(`BesselPotentialSpace.norm_le_of_toDistr_eq_fourierMultiplierCLM`).

Compactness properties of the inclusion, such as the Rellich theorem for distributions with a
common compact support, are statements about this map.

## Main declarations

* `BesselPotentialSpace.continuous_toLp`: the `Lᵖ` function `J^s u` depends continuously on `u`.
* `BesselPotentialSpace.continuous_toDistr`: `H^{s,p}(E, G)` embeds continuously in `𝓢'(E, G)`.
* `BesselPotentialSpace.toDistr_real_smul`: the real action on `H^{s,p}(E, G)` obtained from its
  complex structure acts on the underlying tempered distribution, and
  `BesselPotentialSpace.real_smul_eq_coe_smul`: Mathlib's direct real action is the restriction of
  the complex one.
* `BesselPotentialSpace.continuous_of_continuous_toDistr`: the closed graph criterion for linear
  maps into `H^{s,p}`.
* `BesselPotentialSpace.mapCLM`: the restriction `H^{s,p}(E, G) →L[ℂ] H^{r,q}(E, G')` of an
  operator on tempered distributions that maps `H^{s,p}` into `H^{r,q}`.
* `BesselPotentialSpace.inclusion`: the inclusion `H^{s,p}(E, G) →L[ℂ] H^{r,p}(E, G)` for
  `r ≤ s`.
* `BesselPotentialSpace.toDistr_inclusion`: it does not change the tempered distribution, and
  `BesselPotentialSpace.inclusion_injective`: it is injective.
* `BesselPotentialSpace.inclusion_self`, `BesselPotentialSpace.inclusion_inclusion`: the inclusion
  of a space into itself is the identity, and inclusions compose.
* `BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM`: it is the identity on Schwartz
  functions.
* `BesselPotentialSpace.inclusionLp`: the inclusion `H^{s,p}(E, G) →L[ℂ] Lᵖ(E, G)` for `0 ≤ s`,
  characterised by `BesselPotentialSpace.toTemperedDistribution_inclusionLp` and
  `BesselPotentialSpace.inclusionLp_eq_iff`, and injective
  (`BesselPotentialSpace.inclusionLp_injective`; a.e. form
  `BesselPotentialSpace.ext_of_ae_eq_inclusionLp`, and
  `BesselPotentialSpace.eq_zero_iff_of_inclusionLp_ae_eq` for an element whose `Lᵖ` function is
  continuous). Its normal forms are
  `BesselPotentialSpace.toLp_inclusion`, `BesselPotentialSpace.inclusionLp_zero`,
  `BesselPotentialSpace.inclusionLp_inclusion`, `BesselPotentialSpace.inclusionLp_copy` and
  `BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM`.
* `BesselPotentialSpace.copy_zero`, `BesselPotentialSpace.copy_neg`,
  `BesselPotentialSpace.copy_add`, `BesselPotentialSpace.copy_sub`,
  `BesselPotentialSpace.copy_smul`: transferring an element along `s = s'` is linear.
* `BesselPotentialSpace.hasDerivWithinAt_inclusionLp`: a path differentiable in `H^{r,p}`,
  `0 ≤ r ≤ s`, is differentiable in `Lᵖ`.
* `BesselPotentialSpace.toLp_inclusion_injective`: an element is determined by the `Lᵖ` function
  of its inclusion, and `BesselPotentialSpace.coeFn_toLp_inclusion_add`,
  `BesselPotentialSpace.coeFn_toLp_inclusion_smul`: that function is additive and homogeneous
  almost everywhere; `BesselPotentialSpace.coeFn_inclusionLp_add_ae_eq`,
  `BesselPotentialSpace.coeFn_inclusionLp_sub_ae_eq`,
  `BesselPotentialSpace.coeFn_inclusionLp_add_ae_eq_map_add`,
  `BesselPotentialSpace.coeFn_inclusionLp_sub_ae_eq_map_sub` and
  `BesselPotentialSpace.coeFn_inclusionLp_smul_ae_eq` compute the `Lᵖ` function of a sum,
  difference or multiple from those of its terms.
* `BesselPotentialSpace.toTemperedDistribution_toLp_inclusion`: for `s ≥ 0`, the inclusion into
  `H^{0,p}(E, G) = Lᵖ` exhibits every element of `H^{s,p}(E, G)` as an `Lᵖ` function, which lies
  in `H^{s,p}` (`BesselPotentialSpace.memSobolev_inclusionLp`) and defines `u` again
  (`BesselPotentialSpace.toBesselPotentialSpace_memSobolev_inclusionLp`).
* `BesselPotentialSpace.toLp_inclusion_toBesselPotentialSpace`: for `s ≥ 0`, the `Lᵖ` function of
  the element of `H^{s,p}(E, G)` defined by an `Lᵖ` function `g` is `g`.
* `TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`: for `δ > 0`,
  `J^{-δ} f = G_δ ⋆ f` is an `Lᵖ` function of norm at most `‖f‖_p`;
  `BesselPotentialSpace.toTemperedDistribution_toLp_inclusion_eq_besselPotential`: for `r ≤ s`,
  the `Lᵖ` function of the inclusion of `u` in `H^{r,p}` is `J^{-(s - r)} J^s u`, and
  `BesselPotentialSpace.coeFn_toLp_inclusion_ae_eq_convolution`: for `r < s`, it is
  `G_{s - r} ⋆ J^s u`.
* `BesselPotentialSpace.norm_inclusion_le`, `BesselPotentialSpace.norm_inclusionLp_le`: the
  operator norms of `inclusion` and `inclusionLp` are at most `1`, and
  `BesselPotentialSpace.norm_le_of_toDistr_eq`: an element of `H^{r,p}` with the tempered
  distribution of `u ∈ H^{s,p}` has norm at most `‖u‖`;
  `BesselPotentialSpace.norm_inclusion_le_and_ae_eq`: a finite family of elements of `H^{s,p}`
  with given `Lᵖ` functions serves at every lower order.
* `BesselPotentialSpace.norm_integral_le_norm_inclusion_ofLp`,
  `BesselPotentialSpace.norm_inclusion_ofLp_of_norm_integral_eq`: the `L¹` norm of `J^{-δ} f`.
* `BesselPotentialSpace.coeFn_fourier_toLp_inclusion`: for `p = 2`, on the Fourier side the
  inclusion `H^s ⊆ H^r` is multiplication by `⟨ξ⟩ ^ (r - s)`, and conversely
  `BesselPotentialSpace.toDistr_eq_of_fourier_toLp_ae_eq`: elements of `H^s` and `H^t` whose
  weighted Fourier transforms differ by the weight `⟨ξ⟩ ^ (t - s)` are the same distribution;
  `BesselPotentialSpace.ext_of_fourier_toLp_ae_eq` and
  `BesselPotentialSpace.norm_le_of_fourier_toLp` compare elements of `H^s` on the Fourier side.
* `BesselPotentialSpace.norm_le_of_toDistr_eq_fourierMultiplierCLM`: for `p = 2`, the norm bound
  `‖v‖ ≤ C ‖u‖` when `v ∈ H^r` is the image of `u ∈ H^s` under a Fourier multiplier with symbol
  bounded by `C ⟨ξ⟩ ^ (s - r)`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

namespace BesselPotentialSpace

variable {r s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The underlying tempered distribution of an element of `H^{s,p}(E, G)` depends continuously on
it: it is the Bessel potential of order `-s` of the `Lᵖ` function `toLp u`. -/
theorem continuous_toDistr : Continuous fun u : H^{s, p}(E, G) ↦ u.toDistr := by
  have h := ((besselPotential E G (-s)).comp ((Lp.toTemperedDistributionCLM G volume p).comp
    (toLpₗᵢ E G s p).toContinuousLinearEquiv.toContinuousLinearMap)).continuous
  exact h.congr fun u ↦ by simp

/-- The real action on `H^{s,p}(E, G)` obtained from its complex structure, which is the one
carried by real-linear structures such as products and their submodules, acts on the underlying
tempered distribution. The expression `a • u` instead elaborates to Mathlib's direct real action,
for which `BesselPotentialSpace.toDistr_smul` holds; the two actions agree, but only after
unfolding more than `simp` and `rw` do, so this lemma names the action explicitly. -/
@[simp]
theorem toDistr_real_smul (a : ℝ) (u : H^{s, p}(E, G)) :
    (@HSMul.hSMul ℝ _ _ (@instHSMul _ _ (Module.complexToReal H^{s, p}(E, G)).toSMul) a u).toDistr =
      a • u.toDistr :=
  (rfl)

/-- **Closed graph criterion.** A real-linear map `L` from a Banach space into `H^{s,p}(E, G)` is
continuous as soon as `x ↦ (L x).toDistr` is continuous into the tempered distributions. -/
theorem continuous_of_continuous_toDistr {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (L : X →ₗ[ℝ] H^{s, p}(E, G))
    (hL : Continuous fun x ↦ (L x).toDistr) : Continuous L := by
  refine L.continuous_of_seq_closed_graph fun u x y hu hy ↦ ext ?_
  exact tendsto_nhds_unique ((continuous_toDistr.tendsto y).comp hy) ((hL.tendsto x).comp hu)

section mapCLM

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G']
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Restriction of an operator on tempered distributions to Bessel-potential spaces.** A
continuous linear map `A : 𝓢'(E, G) →L[ℂ] 𝓢'(E, G')` that maps `H^{s,p}(E, G)` into
`H^{r,q}(E, G')` restricts to a bounded operator between these spaces; its continuity is the
closed graph theorem. The exponents `p` and `q` may differ. The restriction keeps the action of
`A` on the underlying tempered distributions (`BesselPotentialSpace.toDistr_mapCLM`). -/
def mapCLM (A : 𝓢'(E, G) →L[ℂ] 𝓢'(E, G'))
    (hA : ∀ u : H^{s, p}(E, G), MemSobolev r q (A u.toDistr)) :
    H^{s, p}(E, G) →L[ℂ] H^{r, q}(E, G') :=
  let L : H^{s, p}(E, G) →ₗ[ℂ] H^{r, q}(E, G') :=
    { toFun u := (hA u).toBesselPotentialSpace
      map_add' u v := ext (by simp)
      map_smul' c u := ext (by simp) }
  { L with
    cont := continuous_of_continuous_toDistr (L.restrictScalars ℝ) <|
      (A.continuous.comp continuous_toDistr).congr fun u ↦ by simp [L] }

/-- `mapCLM A hA` acts on the underlying tempered distributions by `A`. -/
@[simp]
theorem toDistr_mapCLM (A : 𝓢'(E, G) →L[ℂ] 𝓢'(E, G'))
    (hA : ∀ u : H^{s, p}(E, G), MemSobolev r q (A u.toDistr)) (u : H^{s, p}(E, G)) :
    (mapCLM A hA u).toDistr = A u.toDistr :=
  MemSobolev.toBesselPotentialSpace_toDistr _

end mapCLM

/-- The inclusion `H^{s,p}(E, G) ⊆ H^{r,p}(E, G)` of Bessel-potential spaces for `r ≤ s`, as a
continuous linear map: the restriction `BesselPotentialSpace.mapCLM` of the identity of `𝓢'(E, G)`.
It keeps the underlying tempered distribution (`BesselPotentialSpace.toDistr_inclusion`), and it
has operator norm at most `1` for every `p` (`BesselPotentialSpace.norm_inclusion_le`). -/
def inclusion (h : r ≤ s) : H^{s, p}(E, G) →L[ℂ] H^{r, p}(E, G) :=
  mapCLM (.id ℂ _) fun u ↦ u.memSobolev_toDistr.of_le h

@[simp]
theorem toDistr_inclusion (h : r ≤ s) (u : H^{s, p}(E, G)) : (inclusion h u).toDistr = u.toDistr :=
  toDistr_mapCLM _ _ u

/-- The inclusion `H^{s,p} ⊆ H^{r,p}` is injective. -/
theorem inclusion_injective (h : r ≤ s) :
    Function.Injective (inclusion h : H^{s, p}(E, G) → H^{r, p}(E, G)) := fun u v huv ↦
  ext (by simpa using congrArg toDistr huv)

/-- The inclusion of `H^{s,p}` into itself is the identity. -/
@[simp]
theorem inclusion_self (u : H^{s, p}(E, G)) : inclusion le_rfl u = u :=
  ext (by simp)

/-- On Schwartz functions the inclusion `H^{s,p} ⊆ H^{r,p}` is the identity. -/
@[simp]
theorem inclusion_toBesselPotentialSpaceCLM (h : r ≤ s) (u : 𝓢(E, G)) :
    inclusion h (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      SchwartzMap.toBesselPotentialSpaceCLM r p u :=
  ext (by simp)

/-- The continuous inclusion `H^{s,p}(E, G) ⊆ H^{0,p}(E, G) = Lᵖ(E, G)` for `0 ≤ s`. It sends `u`
to the `Lᵖ` function whose tempered distribution is `u.toDistr`
(`BesselPotentialSpace.toTemperedDistribution_inclusionLp`), unlike `BesselPotentialSpace.toLp`,
which sends `u` to its Bessel potential of order `s`. -/
def inclusionLp (hs : 0 ≤ s) : H^{s, p}(E, G) →L[ℂ] Lp G p (volume : Measure E) :=
  (toLpₗᵢ E G 0 p).toContinuousLinearEquiv.toContinuousLinearMap.comp (inclusion hs)

@[simp]
theorem toTemperedDistribution_inclusionLp (hs : 0 ≤ s) (u : H^{s, p}(E, G)) :
    (inclusionLp hs u : 𝓢'(E, G)) = u.toDistr := by
  simpa [inclusionLp] using besselPotential_neg_toLp_eq (f := inclusion hs u)

/-- On `H^{0,p}` the `Lᵖ` part `toLp` has tempered distribution `u.toDistr`. -/
@[simp]
theorem toTemperedDistribution_toLp_zero (u : H^{0, p}(E, G)) :
    (u.toLp : 𝓢'(E, G)) = u.toDistr := by
  simpa using besselPotential_neg_toLp_eq (f := u)

/-- `inclusionLp hs u` is the `Lᵖ` function whose tempered distribution is `u.toDistr`. -/
theorem inclusionLp_eq_iff (hs : 0 ≤ s) {u : H^{s, p}(E, G)} {f : Lp G p (volume : Measure E)} :
    inclusionLp hs u = f ↔ (f : 𝓢'(E, G)) = u.toDistr := by
  refine ⟨fun h ↦ h ▸ toTemperedDistribution_inclusionLp hs u, fun h ↦ ?_⟩
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  simp [h]

/-- The inclusion `H^{s,p} ⊆ Lᵖ` is injective. -/
theorem inclusionLp_injective (hs : 0 ≤ s) :
    Function.Injective (inclusionLp hs : H^{s, p}(E, G) → Lp G p (volume : Measure E)) :=
  fun u v huv ↦ ext (by rw [← toTemperedDistribution_inclusionLp hs, huv,
    toTemperedDistribution_inclusionLp])

section copy

variable {s' : ℝ} (h : s = s')

end copy

/-- On Schwartz functions the inclusion `H^{s,p} ⊆ Lᵖ` is the inclusion of `𝓢` into `Lᵖ`. -/
@[simp]
theorem inclusionLp_toBesselPotentialSpaceCLM (hs : 0 ≤ s) (u : 𝓢(E, G)) :
    inclusionLp hs (SchwartzMap.toBesselPotentialSpaceCLM s p u) = u.toLp p := by
  simp only [inclusionLp, ContinuousLinearMap.comp_apply, inclusion_toBesselPotentialSpaceCLM,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, toLpₗᵢ_apply]
  exact SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero u

/-- For `s ≥ 0`, the `Lᵖ` function `inclusionLp h u` of `u ∈ H^{s,p}(E, G)` lies in `H^{s,p}`. -/
theorem memSobolev_inclusionLp (h : 0 ≤ s) (u : H^{s, p}(E, G)) :
    MemSobolev s p (inclusionLp h u : 𝓢'(E, G)) := by
  rw [toTemperedDistribution_inclusionLp]
  exact u.memSobolev_toDistr

/-- For `s ≥ 0`, the element of `H^{s,p}(E, G)` defined by the `Lᵖ` function `inclusionLp h u` of
`u ∈ H^{s,p}(E, G)` is `u`. -/
theorem toBesselPotentialSpace_memSobolev_inclusionLp (h : 0 ≤ s) (u : H^{s, p}(E, G)) :
    (memSobolev_inclusionLp h u).toBesselPotentialSpace = u :=
  ext (by simp)

section Contraction

/-- **The Bessel potential `J^{-δ}` is a contraction of `Lᵖ`.** For `δ > 0`, `1 ≤ p ≤ ∞` and
`f ∈ Lᵖ`, the tempered distribution `J^{-δ} f` is the `Lᵖ` function `G_δ ⋆ f`, of norm at most
`‖f‖_p`: the Bessel kernel `G_δ` is nonnegative with mass one. -/
theorem _root_.TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm {δ : ℝ}
    (hδ : 0 < δ) (f : Lp G p (volume : Measure E)) :
    ∃ g : Lp G p (volume : Measure E), besselPotential E G (-δ) (f : 𝓢'(E, G)) = g ∧
      g =ᵐ[volume] (fun y ↦ (TauCeti.besselKernel δ y : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (f : E → G) ∧ ‖g‖ ≤ ‖f‖ := by
  set K : E → ℂ := fun y ↦ (TauCeti.besselKernel δ y : ℂ)
  have hK : Integrable K := (TauCeti.integrable_besselKernel hδ).ofReal
  have hK₁ : eLpNorm K 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK]
    simp_rw [K, Complex.norm_real, Real.norm_of_nonneg (TauCeti.besselKernel_nonneg hδ _)]
    rw [TauCeti.integral_besselKernel hδ, ENNReal.ofReal_one]
  have hL : ‖ContinuousLinearMap.lsmul ℂ ℂ (E := G)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
  have hbound : eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : E → G)) p volume ≤
      eLpNorm f p volume :=
    calc eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : E → G)) p volume
        ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := G)‖ₑ * eLpNorm K 1 volume * eLpNorm f p volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq _ le_rfl Fact.out (by rw [inv_one])
            hK.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      _ ≤ eLpNorm f p volume := by
          rw [hK₁, mul_one]
          exact mul_le_of_le_one_left zero_le hL
  have hsymbol : besselPotential E G (-δ) =
      fourierMultiplierCLM G (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)) := by
    rw [besselPotential]
  obtain ⟨g, hg, hgK, hgf⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
    hK (by fun_prop) (funext (TauCeti.fourier_besselKernel hδ)) f (Lp.eLpNorm_lt_top f).ne hbound
  refine ⟨g, by rw [hsymbol]; exact hg, hgK, ?_⟩
  rwa [← Lp.norm_def] at hgf

/-- For `r ≤ s`, the `Lᵖ` function `J^r u` of the inclusion of `u ∈ H^{s,p}` in `H^{r,p}` is
`J^{-(s - r)}` applied to the `Lᵖ` function `J^s u` of `u`, as tempered distributions. -/
theorem toTemperedDistribution_toLp_inclusion_eq_besselPotential (h : r ≤ s)
    (u : H^{s, p}(E, G)) :
    ((inclusion h u).toLp : 𝓢'(E, G)) = besselPotential E G (-(s - r)) (u.toLp : 𝓢'(E, G)) := by
  rw [← (inclusion h u).bessel_toDistr_eq_toLp, toDistr_inclusion,
    ← u.besselPotential_neg_toLp_eq, besselPotential_besselPotential_apply,
    show -s + r = -(s - r) by ring]

/-- For `r < s`, the `Lᵖ` function of the inclusion of `u ∈ H^{s,p}` in `H^{r,p}` is the `Lᵖ`
function `g` representing `J^{-(s - r)}` applied to that of `u`. -/
private theorem toLp_inclusion_eq (h : r < s) (u : H^{s, p}(E, G))
    {g : Lp G p (volume : Measure E)}
    (hg : besselPotential E G (-(s - r)) (u.toLp : 𝓢'(E, G)) = g) :
    (inclusion h.le u).toLp = g :=
  Lp.toTemperedDistribution_injective <| by
    -- `simp only` beta-reduces the injectivity goal to an equation of tempered distributions.
    simp only
    rw [toTemperedDistribution_toLp_inclusion_eq_besselPotential, hg]

/-- **The inclusion `H^{s,p} ⊆ H^{r,p}`, `r ≤ s`, does not increase norms**, for every exponent
`1 ≤ p ≤ ∞`. -/
theorem norm_inclusion_apply_le (h : r ≤ s) (u : H^{s, p}(E, G)) : ‖inclusion h u‖ ≤ ‖u‖ := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [inclusion_self]
  obtain ⟨g, hg, -, hgu⟩ := exists_besselPotential_neg_eq_and_norm_le_norm (sub_pos.2 hlt) u.toLp
  rw [← norm_toLp_eq, toLp_inclusion_eq hlt u hg, ← norm_toLp_eq u]
  exact hgu

end Contraction

section Hilbert

end Hilbert

end BesselPotentialSpace
