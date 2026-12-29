/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/Localization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.BanachSteinhaus
import TauCeti.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.FourierAtom
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.Cone

/-!
# Localization of the wave front set

The definition of microlocal smoothness of a distribution `T` at `(x, ξ)` asks for *one* cutoff `φ`
with `φ x ≠ 0` whose localized Fourier transform `η ↦ T (φ e_η)` decays rapidly in an open cone
around `ξ`. This file shows that the choice of cutoff does not matter near `x`: multiplying `φ` by
a smooth function keeps rapid decay, at the price of shrinking the cone (Hörmander I,
Lemma 8.1.1). Consequently the wave front set of a sum lies in the union of the wave front sets,
multiplication by a smooth function `g` does not enlarge the wave front set and leaves it unchanged
where `g ≠ 0` (for the inclusion, `g` need only be smooth on `Ω`), and the wave front set of the
restriction of a distribution to an open subset is the part of its wave front set lying over that
subset. In particular the wave front set over an
open set depends only on the restriction to it.

The proof expands the multiplier in a Fourier series. If `ψ = φ g` with `g` smooth, choose a compact
set `K` around the support of `φ` and a full lattice `L` none of whose nonzero translates of `K`
meet `K`. On `K`, the function `g` (times a cutoff) is the sum, in the topology of smooth functions
supported in `K`, of its Fourier series along the dual lattice `L^∨`, with rapidly decreasing
coefficients `a_m` (`ContDiffMapSupportedIn.hasSum_fourier_smul_modulate`). Pairing with `T`
turns this into the discrete convolution formula

`T (ψ e_η) = ∑ m : L^∨, a_m T (φ e_(η - m))`

(`Distribution.exists_hasSum_localFourier_of_eq_mul`). The localized Fourier transform grows at
most polynomially (`Distribution.exists_norm_localFourier_le`). For `η` in a smaller cone `Γ'`,
the terms with `‖m‖ ≤ c ‖η‖` evaluate the transform of `φ T` inside the original cone `Γ`, where it
decays rapidly, and the remaining terms are controlled by the rapid decay of `a_m`.

## Main results

* `Distribution.localFourier_eq_complexPairing_modulate`,
  `Distribution.localFourier_eq_complexPairing_mul_modulate`: the localized Fourier transform as
  the pairing with a modulated test function; `Distribution.hasSum_mul_localFourier_neg` pairs
  `T` with a convergent series of modulated cutoffs termwise.
* `Distribution.exists_norm_localFourier_le`: the localized Fourier transform of a distribution
  grows at most polynomially, with a degree and a constant that are uniform over the cutoffs
  supported in a fixed compact set with bounded derivatives
  (`Distribution.exists_forall_norm_localFourier_le`), and also over a set of distributions
  bounded at every test function (`Distribution.exists_norm_localFourier_le_of_bddAbove`,
  `Distribution.exists_forall_norm_localFourier_le_of_bddAbove`, by the Banach–Steinhaus
  theorem); it is moreover Lipschitz with a polynomially growing constant
  (`Distribution.exists_norm_localFourier_sub_le`).
* `Distribution.exists_forall_hasSum_localFourier_of_eq_mul`,
  `Distribution.exists_hasSum_localFourier_of_eq_mul`: the localized Fourier transform with
  cutoff `φ g` is a superposition of translates of the one with cutoff `φ`, whose coefficients
  are the Fourier coefficients `κ 𝓕 (χ g) (m)` of `g` cut off near the support of `φ`, rapidly
  decreasing in `m`, with the same lattice, constant `κ` and cutoff `χ` for every `g`;
  `Distribution.hasSum_localFourier_ofSupportedIn` is the same formula for a cutoff `φ` supported
  in a compact set `K` and a fixed cutoff `χ` equal to one on its support, with the explicit
  Fourier coefficients of `φ`.
* `Distribution.hasSum_fourier_mul_localFourier`,
  `Distribution.hasSum_fourier_ofReal_mul_localFourier`: at the frequency `0`, the pairing of `T`
  with a test function `φ` as the lattice series
  `T φ = ∑ m, (covolume L)⁻¹ 𝓕 φ (m) T.localFourier χ (-m)`;
  `Distribution.hasSum_fourier_add_mul_localFourier` is the same series for `φ e_η`,
  `T (φ e_η) = ∑ m, (covolume L)⁻¹ 𝓕 φ (m + η) T.localFourier χ (-m)`, whose frequencies `-m`
  do not depend on `η`.
* `Distribution.exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul`: decay of each order
  of the localized Fourier transform on a set `Γ` survives multiplication of the cutoff by a smooth
  function, on any set `Γ'` whose conic neighbourhoods `closedBall η (c ‖η‖)` lie in `Γ`.
* `Distribution.IsMicrolocallySmoothAt.exists_nhds_cone`: at a point of microlocal smoothness
  there are a neighbourhood `U` of `x` and an open cone `Γ` around `ξ` such that every cutoff
  supported in `U` has localized Fourier transform rapidly decreasing on `Γ`;
  `IsMicrolocallySmoothAt.exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le`
  makes the decay uniform over the cutoffs supported in `U` with bounded derivatives of some order,
  so that it applies to cutoffs depending on the frequency;
  `Distribution.exists_nhds_cone_forall_forall_one_add_norm_pow_mul_norm_localFourier_le` does so
  for finitely many distributions on one neighbourhood and one cone.
* `Distribution.exists_isOpen_cone_forall_decay_of_isCompact`: the same holds uniformly over a
  compact set `K` of points of microlocal smoothness: there is an open `W ⊇ K` such that it holds
  for every cutoff supported in `W ∪ (dsupport T)ᶜ`, that is, whose support meets the support of
  `T` only inside `W`;
  `exists_isOpen_cone_forall_one_add_norm_pow_mul_norm_localFourier_le_of_isCompact` makes the
  decay uniform over the cutoffs supported in `K` with bounded derivatives of some order, and
  `Distribution.exists_isOpen_cone_forall_decay_of_isClosed_cone` makes the cone contain all the
  nonzero directions of a closed cone at which `T` is microlocally smooth over `K`.
* `Distribution.exists_forall_one_add_norm_pow_mul_norm_localFourier_le_of_disjoint`: rapid decay
  of a localized Fourier transform on a closed cone of directions avoiding the wave front set over
  the support of the cutoff.
* `Distribution.IsMicrolocallySmoothAt.add`, `Distribution.IsMicrolocallySmoothAt.sum`,
  `Distribution.waveFrontSet_add_subset`, `Distribution.waveFrontSet_sub_subset`,
  `Distribution.waveFrontSet_sum_subset`: the wave front set of a sum lies in the union of the
  wave front sets.
* `Distribution.IsMicrolocallySmoothAt.re`: the real part of a distribution is microlocally
  smooth at `(x, ξ)` if the distribution is microlocally smooth at `(x, ξ)` and at `(x, -ξ)`.
* `Distribution.IsMicrolocallySmoothAt.smulLeftCLM`,
  `Distribution.isMicrolocallySmoothAt_smulLeftCLM_iff`,
  `Distribution.waveFrontSet_smulLeftCLM_subset`, `Distribution.mem_waveFrontSet_smulLeftCLM_iff`:
  the wave front set of a smooth multiple `g T` lies in that of `T` over `tsupport g`, with
  equality at the points where `g ≠ 0`, and everywhere when `g` vanishes nowhere over `WF(T)`
  (`Distribution.waveFrontSet_smulLeftCLM_of_forall_mem_ne_zero`), for instance nowhere on `Ω`
  (`Distribution.waveFrontSet_smulLeftCLM_of_ne_zero`).
* `Distribution.IsMicrolocallySmoothAt.smulLeftCLMOfContDiffOn`,
  `Distribution.waveFrontSet_smulLeftCLMOfContDiffOn_subset`: the same inclusion for a multiplier
  `g` that is smooth on `Ω` only.
* `Distribution.isMicrolocallySmoothAt_restrictCLM_iff`, `Distribution.waveFrontSet_restrictCLM`:
  for an open subset `Ω' ≤ Ω`, `WF(T|_{Ω'}) = WF(T) ∩ (Ω' × E)`.
* `Distribution.waveFrontSet_inter_eq_of_restrictCLM_eq`: distributions with the same restriction
  to an open set have the same wave front set over it;
  `Distribution.mem_waveFrontSet_iff_of_isVanishingOn_sub` is the same statement over one point,
  for distributions whose difference vanishes on an open neighbourhood of it.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Lemma 8.1.1 and §8.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter Function Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff SchwartzMap

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

omit [FiniteDimensional ℝ E] in
/-- The localized Fourier transform of `T` with cutoff `φ` at `η` pairs `T` with the modulation by
`-η` of any test function `f` supported in a compact set `K ⊆ Ω` that agrees with `φ`. -/
theorem localFourier_eq_complexPairing_modulate (T : 𝓓'(Ω, ℂ)) {φ : 𝓓(Ω, ℂ)} {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {f : 𝓓_{K}(E, ℂ)} (hf : ∀ x, f x = φ x) (η : E) :
    T.localFourier φ η = T.complexPairing (ofSupportedIn hKΩ (f.modulate (-η))) := by
  refine localFourier_eq T φ fun x ↦ ?_
  simp only [coe_ofSupportedIn, ContDiffMapSupportedIn.modulate_apply, smul_eq_mul, hf]
  rw [mul_comm, Real.fourierChar_apply, inner_neg_right]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ E] in
/-- If the cutoff `ψ` is `φ f` with `f` a test function supported in a compact set `K ⊆ Ω`, the
localized Fourier transform of `T` with cutoff `ψ` at `η` pairs `T` with `φ` times the modulation
of `f` by `-η`. -/
theorem localFourier_eq_complexPairing_mul_modulate (T : 𝓓'(Ω, ℂ)) {φ ψ : 𝓓(Ω, ℂ)}
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) {f : 𝓓_{K}(E, ℂ)} (hψ : ∀ x, ψ x = φ x * f x)
    (η : E) :
    T.localFourier ψ η = T.complexPairing (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      φ.contDiff (ofSupportedIn hKΩ (f.modulate (-η)))) := by
  have hψK : support ψ ⊆ K := fun x hx ↦
    f.support_subset (right_ne_zero_of_mul (a := φ x) (by rwa [← hψ]))
  let ψK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset ψ.contDiff hψK
  rw [localFourier_eq_complexPairing_modulate T hKΩ (f := ψK)
    (fun _ ↦ by simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset]) η]
  congr 1
  ext x
  simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset, TestFunction.bilinLeftCLM_apply, hψ]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Polynomial growth of the localized Fourier transform, uniformly in the cutoff and over a
pointwise bounded set of distributions.** Let `B` be a set of complex distributions whose values at
every real test function are bounded, and `K ⊆ Ω` compact. There are a degree `k` and a constant
`C` such that for every `T ∈ B` and every complex test function `φ` supported in `K` whose
derivatives of order at most `k` are bounded by `M`, the localized Fourier transform
`η ↦ T (φ e_η)` is bounded by `C M (1 + ‖η‖) ^ k`. -/
theorem exists_forall_norm_localFourier_le_of_bddAbove {B : Set 𝓓'(Ω, ℂ)}
    (hB : ∀ φ : 𝓓(Ω, ℝ), BddAbove ((fun T : 𝓓'(Ω, ℂ) ↦ ‖T φ‖) '' B)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ T ∈ B, ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ K → ∀ M : ℝ,
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) →
        ∀ η, ‖T.localFourier φ η‖ ≤ C * M * (1 + ‖η‖) ^ k := by
  -- One continuous seminorm dominates all the members of `B` (Banach–Steinhaus).
  obtain ⟨q, hq, hqB⟩ := exists_continuous_seminorm_forall_norm_complexPairing_le_of_bddAbove hB hKΩ
  -- The modulations of a cutoff grow polynomially in every continuous seminorm.
  obtain ⟨k, C, hk⟩ := ContDiffMapSupportedIn.exists_seminorm_modulate_le q hq
  refine ⟨k, max C 0, le_max_right _ _, fun T hT φ hφ M hM η ↦ ?_⟩
  let φK : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans hφ)
  have h : T.localFourier φ η = T.complexPairing (ofSupportedIn hKΩ (φK.modulate (-η))) :=
    localFourier_eq_complexPairing_modulate T hKΩ
      (fun _ ↦ by simp [φK, ContDiffMapSupportedIn.coe_of_support_subset]) η
  have hS : ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k φK ≤ M :=
    ContDiffMapSupportedIn.supSeminorm_le_of_forall_norm_iteratedFDeriv_le
      ((norm_nonneg _).trans (hM 0 (Nat.zero_le _) η)) hM
  calc ‖T.localFourier φ η‖ ≤ C * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k φK *
        (1 + ‖-η‖) ^ k := by rw [h]; exact (hqB T hT _).trans (hk φK (-η))
    _ ≤ max C 0 * M * (1 + ‖η‖) ^ k := by
        rw [norm_neg]
        gcongr
        exact le_max_left _ _

omit [FiniteDimensional ℝ E] in
/-- **Polynomial growth of the localized Fourier transform, uniformly over a pointwise bounded set
of distributions.** Let `B` be a set of complex distributions whose values at every real test
function are bounded. For a complex test function `φ`, the localized Fourier transforms
`η ↦ T (φ e_η)`, `T ∈ B`, are bounded by `C (1 + ‖η‖) ^ k` for some `C` and `k` independent of
`T`. -/
theorem exists_norm_localFourier_le_of_bddAbove {B : Set 𝓓'(Ω, ℂ)}
    (hB : ∀ φ : 𝓓(Ω, ℝ), BddAbove ((fun T : 𝓓'(Ω, ℂ) ↦ ‖T φ‖) '' B)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (C : ℝ) (k : ℕ), ∀ T ∈ B, ∀ η, ‖T.localFourier φ η‖ ≤ C * (1 + ‖η‖) ^ k := by
  let K : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
  obtain ⟨k, C, -, hk⟩ := exists_forall_norm_localFourier_le_of_bddAbove hB (K := K)
    φ.tsupport_subset
  let φK : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff (subset_tsupport _)
  refine ⟨C * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k φK, k,
    fun T hT ↦ hk T hT φ subset_rfl _ fun i hi x ↦ ?_⟩
  have h := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ (i := i) (f := φK)
    (x := x)
  simp only [φK] at h
  exact h.trans (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)
    (Finset.mem_Iic.2 hi) φK)

omit [FiniteDimensional ℝ E] in
/-- **Polynomial growth of the localized Fourier transform.** For a complex distribution `T` and a
complex test function `φ`, the localized Fourier transform `η ↦ T (φ e_η)` is bounded by
`C (1 + ‖η‖) ^ k` for some `C` and `k`. -/
theorem exists_norm_localFourier_le (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (C : ℝ) (k : ℕ), ∀ η, ‖T.localFourier φ η‖ ≤ C * (1 + ‖η‖) ^ k := by
  obtain ⟨C, k, h⟩ := exists_norm_localFourier_le_of_bddAbove (B := {T}) (fun φ ↦ by simp) φ
  exact ⟨C, k, h T rfl⟩

/-- **The localized Fourier transform of a smooth multiple, with explicit coefficients.** For a
cutoff `φ` and a neighbourhood `U` of `tsupport φ`, there are a discrete subgroup `L` of `E`, a
constant `κ` and a smooth compactly supported `χ` with `tsupport χ ⊆ U ∩ Ω` such that for every
`g` smooth on `Ω` and every cutoff `ψ = φ g`,
`T (ψ e_η) = ∑ m : L, κ 𝓕 (χ g) (m) T (φ e_(η - m))`
for every frequency `η`. This is the discrete form of the convolution formula
`(φ g T)^ = ĝ * (φ T)^`: the coefficients are those of a Fourier series of `χ g` on a compact set
around the support of `φ`, and the same `L`, `κ` and `χ` serve for every `g`. -/
theorem exists_forall_hasSum_localFourier_of_eq_mul [MeasurableSpace E] [BorelSpace E]
    (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {U : Set E} (hU : U ∈ 𝓝ˢ (tsupport φ)) :
    ∃ (L : Submodule ℤ E) (κ : ℂ) (χ : E → ℝ), DiscreteTopology L ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U ∩ Ω ∧
      ∀ ⦃g : E → ℂ⦄, ContDiffOn ℝ ∞ g Ω → ∀ ⦃ψ : 𝓓(Ω, ℂ)⦄, (∀ x, ψ x = φ x * g x) → ∀ η,
        HasSum (fun m : L ↦ κ * 𝓕 (fun x ↦ (χ x : ℂ) * g x) m * T.localFourier φ (η - m))
          (T.localFourier ψ η) := by
  -- Enclose the inner test’s support in `K` and choose a lattice with disjoint translates of `K`.
  obtain ⟨χ₁, -, hχ₁1, hχ₁U⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) hU
  obtain ⟨K₂, hK₂, hχ₁K₂, hKΩ⟩ :=
    exists_compact_between χ₁.hasCompactSupport Ω.isOpen χ₁.tsupport_subset
  let K : Compacts E := ⟨K₂, hK₂⟩
  obtain ⟨χ, hχ⟩ := ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior
    (K := ⟨tsupport χ₁, χ₁.hasCompactSupport⟩) (K' := K) (n := ⊤) (F := ℂ) hχ₁K₂
  have hχ₁φ {x : E} (hx : φ x ≠ 0) : χ₁ x = 1 := hχ₁1.self_of_nhdsSet x (subset_tsupport _ hx)
  obtain ⟨L, _, _, hL⟩ := ZLattice.exists_forall_add_mem_eq_zero_of_isBounded hK₂.isBounded
  refine ⟨ZLattice.dual L, (ZLattice.covolume L : ℂ)⁻¹, χ₁, inferInstance, χ₁.contDiff,
    χ₁.hasCompactSupport, subset_inter (subset_of_mem_nhdsSet hχ₁U) χ₁.tsupport_subset,
    fun g hg ψ hψ η ↦ ?_⟩
  -- The function `χ₁ g`, expanded in the modulations of the cutoff `χ`.
  have hχ₁g : ContDiff ℝ ∞ fun x ↦ (χ₁ x : ℂ) * g x := by
    simpa [Complex.real_smul] using hg.contDiff_smul_of_tsupport_subset Ω.isOpen
      χ₁.contDiff.contDiffOn χ₁.tsupport_subset
  have hfχ : support (fun x ↦ (χ₁ x : ℂ) * g x) ⊆ tsupport χ₁ :=
    fun _ hx ↦ subset_tsupport _ (by simpa using left_ne_zero_of_mul hx)
  let f : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset hχ₁g
    (hfχ.trans (hχ₁K₂.trans interior_subset))
  have hf : ⇑f = fun x ↦ (χ₁ x : ℂ) * g x :=
    funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hexp := ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L f χ
    (fun x hx ℓ h ↦ Subtype.ext (hL x hx ℓ ℓ.property h)) (hχ.mono (by rw [hf]; exact hfχ))
  -- Pair the expansion with `T`, after modulating by `-η` and multiplying by `φ`.
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L
    (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff ∘L
      ofSupportedInCLM ℂ (K := K) hKΩ ∘L ContDiffMapSupportedIn.modulateCLM (-η))
  have hΛ (h : 𝓓_{K}(E, ℂ)) : Λ h = T.complexPairing
      (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff
        (ofSupportedIn hKΩ (h.modulate (-η)))) := by
    simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
      ContDiffMapSupportedIn.modulateCLM_apply]
  have h1 : Λ f = T.localFourier ψ η := by
    rw [hΛ, localFourier_eq_complexPairing_mul_modulate T hKΩ (φ := φ) (f := f) fun x ↦ ?_]
    by_cases hx : φ x = 0
    · simp [hψ, hx]
    · simp [hf, hψ, hχ₁φ hx]
  have h2 (m : ZLattice.dual L) (a : ℂ) :
      Λ (a • χ.modulate m) = a * T.localFourier φ (η - m) := by
    rw [map_smul, smul_eq_mul, hΛ, ContDiffMapSupportedIn.modulate_modulate,
      localFourier_eq_complexPairing_mul_modulate T hKΩ (φ := φ) (f := χ) fun x ↦ ?_, neg_sub,
      sub_eq_add_neg]
    by_cases hx : φ x = 0
    · simp [hx]
    · have hxχ : χ x = 1 := hχ (subset_tsupport χ₁ (by simp [hχ₁φ hx]))
      simp [hxχ]
  rw [← h1, ← hf]
  exact (hexp.map Λ Λ.continuous).congr_fun fun m ↦ (h2 m _).symm

/-- **The localized Fourier transform of a smooth multiple.** If the cutoff `ψ` is `φ g` with `g`
smooth on `Ω`, then there are a subgroup `L` of `E` and rapidly decreasing coefficients `a : L → ℂ`
such that
`T (ψ e_η) = ∑ m : L, a m T (φ e_(η - m))`
for every frequency `η`. This is the discrete form of the convolution formula
`(φ g T)^ = ĝ * (φ T)^`: the coefficients are those of a Fourier series of `g` on a compact set
around the support of `φ` (`Distribution.exists_forall_hasSum_localFourier_of_eq_mul`). -/
theorem exists_hasSum_localFourier_of_eq_mul (T : 𝓓'(Ω, ℂ)) {φ ψ : 𝓓(Ω, ℂ)} {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hψ : ∀ x, ψ x = φ x * g x) :
    ∃ (L : Submodule ℤ E) (a : L → ℂ),
      (∀ j : ℕ, Summable fun m : L ↦ (1 + ‖(m : E)‖) ^ j * ‖a m‖) ∧
        ∀ η, HasSum (fun m : L ↦ a m * T.localFourier φ (η - m)) (T.localFourier ψ η) := by
  borelize E
  obtain ⟨L, κ, χ, hL, hχ, hχc, hχΩ, hsum⟩ :=
    exists_forall_hasSum_localFourier_of_eq_mul T φ univ_mem
  refine ⟨L, fun m ↦ κ * 𝓕 (fun x ↦ (χ x : ℂ) * g x) m, fun j ↦ ?_, hsum hg hψ⟩
  -- `χ g` is a test function on `tsupport χ`, whose Fourier transform decays rapidly along `L`.
  have hχg : ContDiff ℝ ∞ fun x ↦ (χ x : ℂ) * g x := by
    simpa [Complex.real_smul] using hg.contDiff_smul_of_tsupport_subset Ω.isOpen
      hχ.contDiffOn (hχΩ.trans inter_subset_right)
  have hsupp : support (fun x ↦ (χ x : ℂ) * g x) ⊆ (⟨tsupport χ, hχc⟩ : Compacts E) :=
    fun x hx ↦ subset_tsupport _ (by simpa using left_ne_zero_of_mul hx)
  have h := ContDiffMapSupportedIn.summable_one_add_norm_pow_mul_norm_fourier L
    (ContDiffMapSupportedIn.of_support_subset hχg hsupp) j
  rw [show ⇑(ContDiffMapSupportedIn.of_support_subset hχg hsupp) = fun x ↦ (χ x : ℂ) * g x from
    funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _] at h
  refine (h.mul_left ‖κ‖).congr fun m ↦ ?_
  rw [norm_mul]
  ring

/-- **Localization of decay** (Hörmander I, Lemma 8.1.1). Suppose `(1 + ‖η‖) ^ N` times the
localized Fourier transform of `T` with cutoff `φ` is bounded on a set `Γ`, and `Γ'` is a set such
that for some `c > 0` the closed ball of radius `c ‖η‖` about every `η ∈ Γ'` lies in `Γ`. Then for
every cutoff `ψ = φ g` with `g` smooth on `Ω`, `(1 + ‖η‖) ^ N` times the localized Fourier
transform of `T` with cutoff `ψ` is bounded on `Γ'`. Each point `ξ` of an open cone `Γ` lies in
an open cone `Γ'` of this kind (`IsOpen.exists_cone_closedBall_subset`). -/
theorem exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul {T : 𝓓'(Ω, ℂ)}
    {φ ψ : 𝓓(Ω, ℂ)} {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) (hψ : ∀ x, ψ x = φ x * g x)
    {Γ Γ' : Set E} {c : ℝ} (hc : 0 < c) (hΓ' : ∀ η ∈ Γ', closedBall η (c * ‖η‖) ⊆ Γ)
    {N : ℕ} (hdecay : ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C) :
    ∃ C, ∀ η ∈ Γ', (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
  obtain ⟨L, a, ha, hsum⟩ := exists_hasSum_localFourier_of_eq_mul T hg hψ
  obtain ⟨C₀, k, hF⟩ := exists_norm_localFourier_le T φ
  obtain ⟨D, -, hD⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_le_of_hasSum (𝕜 := ℂ)
    (fun m : L ↦ (m : E)) hF hc hΓ' hdecay
  exact ⟨_, fun η hη ↦ hD a (ha _) η hη _ (hsum η)⟩

/-- **Independence of the cutoff.** If `T` is microlocally smooth at `(x, ξ)`, then there are a
neighbourhood `U` of `x` and an open cone `Γ` containing `ξ` such that for *every* test function
`ψ` supported in `U`, the localized Fourier transform of `T` with cutoff `ψ` decays rapidly on
`Γ`. -/
theorem IsMicrolocallySmoothAt.exists_nhds_cone {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) :
    ∃ U ∈ 𝓝 x, ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U →
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
  obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  obtain ⟨Γ', hΓ'o, hξ', hcone', c, hc, hΓ'⟩ := hΓ.exists_cone_closedBall_subset hcone hξ
  -- Near `x` every cutoff is a smooth multiple of `φ`.
  refine ⟨Function.support φ, φ.continuous.isOpen_support.mem_nhds hφx, Γ', hΓ'o, hξ', hcone',
    fun ψ hψ N ↦ ?_⟩
  obtain ⟨g, hψg⟩ :=
    exists_eq_mul_of_tsupport_subset_support (fun _ _ ↦ φ.contDiff.contDiffAt) hψ
  exact exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul g.contDiff.contDiffOn hψg hc hΓ'
    (hdecay N)

/-- **The localized Fourier transform as a discrete convolution.** Let `L` be a full lattice and
`K ⊆ Ω` a compact set meeting none of its translates by nonzero vectors of `L`, and let `χ` be a
smooth function supported in `K` equal to one on the support of `φ`. Then the localized Fourier
transform of `T` with cutoff `φ` is the superposition of translates of the one with cutoff `χ`,

`T (φ e_η) = ∑ m : L^∨, ((covolume L)⁻¹ 𝓕 φ (m)) T (χ e_(η - m))`,

obtained by pairing `T` with the Fourier expansion
`ContDiffMapSupportedIn.hasSum_fourier_smul_modulate` of `φ` in the modulations of `χ`. -/
theorem hasSum_localFourier_ofSupportedIn [MeasurableSpace E] [BorelSpace E] (T : 𝓓'(Ω, ℂ))
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L]
    (hL : ∀ x ∈ K, ∀ ℓ : L, x + ℓ ∈ K → ℓ = 0) {φ χ : 𝓓_{K}(E, ℂ)}
    (hχ : EqOn χ 1 (support φ)) (η : E) :
    HasSum (fun m : ZLattice.dual L ↦ ((ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φ : E → ℂ) m) •
      T.localFourier (ofSupportedIn hKΩ χ) (η - m)) (T.localFourier (ofSupportedIn hKΩ φ) η) := by
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L ofSupportedInCLM ℂ hKΩ ∘L
    ContDiffMapSupportedIn.modulateCLM (-η)
  have h1 : Λ φ = T.localFourier (ofSupportedIn hKΩ φ) η := by
    simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
      ContDiffMapSupportedIn.modulateCLM_apply]
    exact (localFourier_eq_complexPairing_modulate T hKΩ (fun _ ↦ rfl) η).symm
  have h2 (m : ZLattice.dual L) (a : ℂ) :
      Λ (a • χ.modulate m) = a • T.localFourier (ofSupportedIn hKΩ χ) (η - m) := by
    simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM, map_smul,
      ContDiffMapSupportedIn.modulateCLM_apply, ContDiffMapSupportedIn.modulate_modulate]
    rw [localFourier_eq_complexPairing_modulate T hKΩ (f := χ) (fun _ ↦ rfl), neg_sub,
      sub_eq_add_neg]
  have hsum := (ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L φ χ hL hχ).map Λ
    Λ.continuous
  rw [h1] at hsum
  simpa only [Function.comp_def, h2] using hsum

/-- **The pairing with a test function as a lattice Fourier series.** Let `L` be a full lattice
none of whose nonzero vectors translates `tsupport χ` into a set meeting it. If `χ = 1` on the
support of a test function `φ`, then

`T φ = ∑ m : L^∨, (covolume L)⁻¹ 𝓕 φ (m) T.localFourier χ (-m)`.

This is the frequency `η = 0` of `Distribution.hasSum_localFourier_ofSupportedIn`. -/
theorem hasSum_fourier_mul_localFourier [MeasurableSpace E] [BorelSpace E] (T : 𝓓'(Ω, ℂ))
    (χ : 𝓓(Ω, ℂ)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ x ∈ tsupport χ, ∀ ℓ ∈ L, x + ℓ ∈ tsupport χ → ℓ = 0) {φ : 𝓓(Ω, ℂ)}
    (hφ : EqOn (χ : E → ℂ) 1 (support φ)) :
    HasSum (fun m : ZLattice.dual L ↦ (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φ : E → ℂ) m *
      T.localFourier χ (-m)) (T.complexPairing φ) := by
  let K : Compacts E := ⟨tsupport χ, χ.hasCompactSupport⟩
  have hKΩ : (K : Set E) ⊆ Ω := χ.tsupport_subset
  have hφK : support (φ : E → ℂ) ⊆ K := fun y hy ↦ subset_tsupport _ (by simp [hφ hy])
  let χK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset χ.contDiff (subset_tsupport _)
  let φK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset φ.contDiff hφK
  have hχK : ofSupportedIn hKΩ χK = χ := by
    ext y
    simp [χK, ContDiffMapSupportedIn.coe_of_support_subset]
  have hφK' : ofSupportedIn hKΩ φK = φ := by
    ext y
    simp [φK, ContDiffMapSupportedIn.coe_of_support_subset]
  have hφK'' : (φK : E → ℂ) = φ := funext (ContDiffMapSupportedIn.coe_of_support_subset _ _)
  have h := hasSum_localFourier_ofSupportedIn T hKΩ L
    (fun x hx ℓ h ↦ Subtype.ext (hL x hx ℓ ℓ.property h)) (φ := φK) (χ := χK) (fun y hy ↦ by
      rw [hφK''] at hy
      simpa [χK, ContDiffMapSupportedIn.coe_of_support_subset] using hφ hy) 0
  rw [hχK, hφK', localFourier_at_zero, hφK''] at h
  simpa only [zero_sub, smul_eq_mul] using h

/-- `Distribution.hasSum_fourier_mul_localFourier` for a real test function `φ`:
`T φ = ∑ m : L^∨, (covolume L)⁻¹ 𝓕 φ (m) T.localFourier χ (-m)`. -/
theorem hasSum_fourier_ofReal_mul_localFourier [MeasurableSpace E] [BorelSpace E]
    (T : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ x ∈ tsupport χ, ∀ ℓ ∈ L, x + ℓ ∈ tsupport χ → ℓ = 0) {φ : 𝓓(Ω, ℝ)}
    (hφ : EqOn (χ : E → ℂ) 1 (support φ)) :
    HasSum (fun m : ZLattice.dual L ↦ (ZLattice.covolume L : ℂ)⁻¹ *
      𝓕 (fun y ↦ (φ y : ℂ)) m * T.localFourier χ (-m)) (T φ) := by
  have h := hasSum_fourier_mul_localFourier T χ L hL (φ := postcompCLM (𝕜 := ℝ) ofRealCLM φ)
    fun y hy ↦ hφ (by simpa using hy)
  simpa only [complexPairing_postcompCLM_ofRealCLM, postcompCLM_apply, Function.comp_def,
    ofRealCLM_apply] using h

/-- The sum of two distributions microlocally smooth at `(x, ξ)` is microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.add {S T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (hS : S.IsMicrolocallySmoothAt x ξ) (hT : T.IsMicrolocallySmoothAt x ξ) :
    (S + T).IsMicrolocallySmoothAt x ξ := by
  have hx : x ∈ Ω := by
    obtain ⟨φ, hφ, -⟩ := isMicrolocallySmoothAt_iff.1 hS
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  obtain ⟨U, hU, Γ, hΓ, hξ, hcone, hdS⟩ := hS.exists_nhds_cone
  obtain ⟨V, hV, Γ', hΓ', hξ', hcone', hdT⟩ := hT.exists_nhds_cone
  -- A cutoff supported in `U ∩ V` serves for both distributions, on the cone `Γ ∩ Γ'`.
  obtain ⟨ψ, hψ, hψx⟩ := exists_tsupport_subset_apply_eq (n := ⊤) (inter_mem hU hV) hx (1 : ℂ)
  refine isMicrolocallySmoothAt_iff.2 ⟨ψ, by simp [hψx], Γ ∩ Γ', hΓ.inter hΓ', ⟨hξ, hξ'⟩,
    fun t ht η hη ↦ ⟨hcone t ht η hη.1, hcone' t ht η hη.2⟩, fun N ↦ ?_⟩
  obtain ⟨C, hC⟩ := hdS ψ (hψ.trans inter_subset_left) N
  obtain ⟨C', hC'⟩ := hdT ψ (hψ.trans inter_subset_right) N
  refine ⟨C + C', fun η hη ↦ ?_⟩
  rw [localFourier_add]
  calc (1 + ‖η‖) ^ N * ‖S.localFourier ψ η + T.localFourier ψ η‖
      ≤ (1 + ‖η‖) ^ N * ‖S.localFourier ψ η‖ + (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ := by
        rw [← mul_add]
        gcongr
        exact norm_add_le _ _
    _ ≤ C + C' := add_le_add (hC η hη.1) (hC' η hη.2)

section SmulLeft

variable {g : E → ℝ}

/-- A multiple `g T` of a distribution microlocally smooth at `(x, ξ)`, by a function `g` smooth on
`Ω` only, is microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.smulLeftCLMOfContDiffOn {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) (hg : ContDiffOn ℝ ∞ g Ω) :
    (smulLeftCLMOfContDiffOn hg T).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  obtain ⟨Γ', hΓ'o, hξ', hcone', c, hc, hΓ'⟩ := hΓ.exists_cone_closedBall_subset hcone hξ
  -- The same cutoff `φ` works for `g T` on the smaller cone `Γ'`, since `g T` with cutoff `φ`
  -- is `T` with cutoff `g φ`, and Lemma 8.1.1 only needs `g` smooth on `Ω`.
  refine isMicrolocallySmoothAt_iff.2 ⟨φ, hφx, Γ', hΓ'o, hξ', hcone', fun N ↦ ?_⟩
  simp only [localFourier_smulLeftCLMOfContDiffOn]
  exact exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul
    (ofRealCLM.contDiff.comp_contDiffOn hg) (fun y ↦ by simp [mul_comm]) hc hΓ' (hdecay N)

/-- A smooth multiple `g T` of a distribution microlocally smooth at `(x, ξ)` is microlocally
smooth there. -/
theorem IsMicrolocallySmoothAt.smulLeftCLM {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM Ω ℂ ⊤ g T).IsMicrolocallySmoothAt x ξ :=
  smulLeftCLMOfContDiffOn_eq_smulLeftCLM (Ω := Ω) (F := ℂ) hg ▸
    h.smulLeftCLMOfContDiffOn hg.contDiffOn

/-- Where `g` does not vanish, a smooth multiple `g T` is microlocally smooth exactly where `T`
is. -/
theorem isMicrolocallySmoothAt_smulLeftCLM_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} (hg : ContDiff ℝ ∞ g)
    (hx : g x ≠ 0) :
    (smulLeftCLM Ω ℂ ⊤ g T).IsMicrolocallySmoothAt x ξ ↔ T.IsMicrolocallySmoothAt x ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smulLeftCLM hg⟩
  -- A cutoff `φ` for `g T` gives the cutoff `g φ` for `T`, which does not vanish at `x`.
  obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  refine isMicrolocallySmoothAt_iff.2
    ⟨TestFunction.smulLeftCLM _ _ _ g φ, by simp [hg, hx, hφx], Γ, hΓ, hξ, hcone, ?_⟩
  simpa [localFourier_smulLeftCLM T hg] using hdecay

end SmulLeft

section Restriction

variable {Ω' : Opens E}

/-- At a point of an open subset `Ω' ≤ Ω`, the restriction `T|_{Ω'}` is microlocally smooth
exactly where `T` is. -/
theorem isMicrolocallySmoothAt_restrictCLM_iff (h : Ω' ≤ Ω) {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (hx : x ∈ Ω') :
    (restrictCLM T : 𝓓'(Ω', ℂ)).IsMicrolocallySmoothAt x ξ ↔ T.IsMicrolocallySmoothAt x ξ := by
  constructor
  · -- A cutoff on `Ω'`, extended by zero, is a cutoff on `Ω`.
    intro hT
    obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 hT
    exact isMicrolocallySmoothAt_iff.2 ⟨TestFunction.monoCLM ℝ φ, by simpa [h] using hφx, Γ, hΓ,
      hξ, hcone, by simpa using hdecay⟩
  · -- Every cutoff supported near `x` works for `T`; take one supported in `Ω'`.
    intro hT
    obtain ⟨U, hU, Γ, hΓ, hξ, hcone, hdecay⟩ := hT.exists_nhds_cone
    obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (Ω := Ω') (n := ⊤) hU hx (1 : ℂ)
    refine isMicrolocallySmoothAt_iff.2 ⟨φ, by simp [hφx], Γ, hΓ, hξ, hcone, fun N ↦ ?_⟩
    simp only [localFourier_restrictCLM]
    exact hdecay _ (by simpa [h] using hφ) N

end Restriction

end Distribution
