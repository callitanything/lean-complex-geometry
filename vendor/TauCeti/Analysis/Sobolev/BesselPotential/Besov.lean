/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Besov.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Bessel-potential spaces between Besov spaces

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real inner product space, with
inhomogeneous Littlewood–Paley blocks `Δⱼ`, and let `1 ≤ p ≤ ∞`. For every real `s`, Mathlib's
Bessel-potential space `H^{s,p}` lies between two Besov spaces built from `φ`:

`B^s_{p,1} ⊆ H^{s,p} ⊆ B^s_{p,∞}`,

with continuous inclusions that keep the underlying tempered distribution. The fine index `q`
of `B^s_{p,q}` is what separates the three spaces; the smoothness `s` and the integrability `p`
are the same.

Both inclusions rest on the localized estimate `‖J^s Δⱼ u‖_p ≤ C 2^{js} ‖Δⱼ u‖_p` for the
Bessel potential `J^s` on a single block, with `C` independent of `j` and `p`
(`TemperedDistribution.exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le`).

* If `J^s u = f ∈ Lᵖ`, then `Δⱼ u = J^{-s} Δⱼ f`, because the blocks commute with the Bessel
  potentials. The blocks are bounded on `Lᵖ` uniformly in `j`, so the localized estimate of order
  `-s` gives `2^{js} ‖Δⱼ u‖_p ≤ C ‖f‖_p` for every `j`: this is `u ∈ B^s_{p,∞}`.
* If the weighted blocks `2^{js} ‖Δⱼ u‖_p` are summable, then by the localized estimate of order
  `s` the series `∑ⱼ J^s Δⱼ u` converges absolutely in `Lᵖ`. Since `u = ∑ⱼ Δⱼ u` in the tempered
  distributions and `J^s` is continuous there, its sum is `J^s u`, which is therefore an `Lᵖ`
  function: this is `u ∈ H^{s,p}`.

At `p = q = 2` the inclusions close up: for a complex Hilbert space `H`, the Besov space
`B^s_{2,2}` and the Bessel-potential space `H^{s,2}` contain the same tempered distributions, with
equivalent norms,

`‖u‖_{H^s}² = ‖J^s u‖₂² ≍ ∑ⱼ 2^{2js} ‖Δⱼ u‖₂² = ‖u‖_{B^s_{2,2}}²`,

with constants depending on `φ` and `s`. The order `0` case is Plancherel's theorem for the blocks:
the blocks of an `L²` function are square summable in `L²`
(`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_sum_norm_sq_le`), and a tempered
distribution whose blocks are square-summable `L²` functions is an `L²` function
(`TemperedDistribution.exists_eq_and_norm_sq_le_of_littlewoodPaleyBlock_eq`). The localized
estimate at `p = 2` for `J^s` and `J^{-s}` reduces every order to order `0`. Thus at `p = q = 2`
the Besov scale is the Sobolev scale, which is how statements proved for Besov spaces (dyadic
estimates, paraproducts) specialize to `H^s`.

## Main declarations

* `TemperedDistribution.MemSobolev.memBesov`: `H^{s,p} ⊆ B^s_{p,∞}` for tempered distributions.
* `TemperedDistribution.MemBesov.memSobolev`: `B^s_{p,1} ⊆ H^{s,p}` for tempered distributions.
* `TemperedDistribution.MemSobolev.of_le`: consequently `H^{s,p} ⊆ H^{s',p}` for `s' ≤ s`.
* `BesselPotentialSpace.toBesovSpace`: the inclusion `H^{s,p} → B^s_{p,∞}` as a continuous
  linear map.
* `TauCeti.BesovSpace.toBesselPotentialSpace`: the inclusion `B^s_{p,1} → H^{s,p}` as a
  continuous linear map.
* `TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_of_lt`: for `p ≤ q` and
  `δ > n (1/p - 1/q)` in dimension `n`, the Bessel potential `J^{-δ}` is bounded from `Lᵖ` to
  `L^q`, including `q = ∞`.
* `SchwartzMap.memBesov`: Schwartz functions lie in every Besov space `B^s_{p,q}`, `q ≠ 0`, since
  they lie in `H^{s+1,p} ⊆ B^{s+1}_{p,∞}`.
* `SchwartzMap.toBesovSpaceCLM`: the inclusion of the Schwartz functions in `B^s_{p,q}` as a
  continuous linear map, with blocks computed by `TauCeti.BesovSpace.block_toBesovSpaceCLM`.
* `TemperedDistribution.memBesov_two_two_iff_memSobolev`: `u ∈ B^s_{2,2}` if and only if
  `u ∈ H^{s,2}`.
* `MeasureTheory.Lp.memBesov_zero_two_two`: the inclusion `L² ⊆ B^0_{2,2}`, the case `s = 0`.
* `TauCeti.BesovSpace.besselPotentialSpaceEquiv`: the identity on tempered distributions as an
  isomorphism of normed spaces `B^s_{2,2} ≃L[ℂ] H^{s,2}`.
* `TauCeti.BesovSpace.exists_besselPotential_toDistr_eq_and_norm_le` and
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_besselPotential_eq`: the same equivalence
  of norms, stated for tempered distributions `u` and the `L²` functions `J^s u`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Theorem 6.2.4.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Chapter 2 (the Littlewood–Paley decomposition and Besov spaces).
* H. Triebel, *Theory of Function Spaces*, Section 2.3.3, Proposition 2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TemperedDistribution

variable (φ s) in
/-- The quantitative form of `H^{s,p} ⊆ B^s_{p,∞}`: if `J^s u = f ∈ Lᵖ`, then every block
`Δⱼ u` is an `Lᵖ` function `g` with `2^{js} ‖g‖_p ≤ C ‖f‖_p`, for a constant `C` independent of
`p` and `j`. -/
private theorem exists_littlewoodPaleyBlock_eq_and_rpow_mul_norm_le_of_besselPotential_eq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), besselPotential E F s u = f → ∀ j : ℕ,
      ∃ g : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j u = g ∧ 2 ^ (s * j) * ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₂, hC₂, hJ⟩ := exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ (-s)
  refine ⟨C₂ * max C₁ 0, by positivity, fun {p} _ u f hf j ↦ ?_⟩
  -- `Δⱼ f` is an `Lᵖ` function `f₁`, and `Δⱼ u = J^{-s} Δⱼ f` is the `Lᵖ` function `g`.
  obtain ⟨f₁, hf₁, hf₁f⟩ := hC₁ j f
  obtain ⟨g, hg, hgf₁⟩ := hJ j (f : 𝓢'(E, F)) f₁ hf₁
  have hu : u = besselPotential E F (-s) f := ((besselPotential_neg_apply_eq_iff s _ _).2 hf).symm
  refine ⟨g, by rw [hu, littlewoodPaleyBlock_besselPotential_comm, hg], ?_⟩
  -- The weights `2^{js}` and `2^{-js}` cancel.
  have hcancel : (2 : ℝ) ^ (s * j) * 2 ^ (-s * j) = 1 := by
    rw [← Real.rpow_add two_pos, neg_mul, add_neg_cancel, Real.rpow_zero]
  calc 2 ^ (s * j) * ‖g‖ ≤ 2 ^ (s * j) * (C₂ * 2 ^ (-s * j) * ‖f₁‖) := by gcongr
    _ = C₂ * ‖f₁‖ := by linear_combination C₂ * ‖f₁‖ * hcancel
    _ ≤ C₂ * (max C₁ 0 * ‖f‖) := by
        gcongr
        exact hf₁f.trans (by gcongr; exact le_max_left _ _)
    _ = C₂ * max C₁ 0 * ‖f‖ := by ring

/-- **`H^{s,p} ⊆ B^s_{p,∞}`.** A tempered distribution in the Bessel-potential space `H^{s,p}`
lies in the Besov space `B^s_{p,∞}` built from any Littlewood–Paley partition. -/
theorem MemSobolev.memBesov {u : 𝓢'(E, F)} (hu : u.MemSobolev s p) (φ : ContDiffBump (0 : E)) :
    u.MemBesov φ s p ∞ := by
  obtain ⟨C, -, hC⟩ :=
    exists_littlewoodPaleyBlock_eq_and_rpow_mul_norm_le_of_besselPotential_eq (F := F) φ s
  obtain ⟨f, hf⟩ := hu
  choose g hg hgf using hC u f hf
  refine memBesov_iff.2 ⟨g, hg, memℓp_infty ⟨C * ‖f‖, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (by positivity)]
  exact hgf j

variable (φ s) in
/-- The quantitative form of `B^s_{p,1} ⊆ H^{s,p}`: if the blocks `Δⱼ u` are `Lᵖ` functions `fⱼ`
with `∑ⱼ 2^{js} ‖fⱼ‖_p < ∞`, then `J^s u` is an `Lᵖ` function `g` with
`‖g‖_p ≤ C ∑ⱼ 2^{js} ‖fⱼ‖_p`, for a constant `C` independent of `p`. -/
private theorem exists_besselPotential_eq_and_norm_le_of_summable :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : 𝓢'(E, F))
      (f : ℕ → Lp F p (volume : Measure E)), (∀ j, littlewoodPaleyBlock F φ j u = f j) →
      Summable (fun j : ℕ ↦ 2 ^ (s * j) * ‖f j‖) →
      ∃ g : Lp F p (volume : Measure E), besselPotential E F s u = g ∧
        ‖g‖ ≤ C * ∑' j : ℕ, 2 ^ (s * j) * ‖f j‖ := by
  obtain ⟨C, hC, hJ⟩ := exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ s
  refine ⟨C, hC, fun {p} _ u f hf hsum ↦ ?_⟩
  -- `J^s Δⱼ u` is the `Lᵖ` function `h j`, and these are absolutely summable in `Lᵖ`.
  choose h hh hhf using fun j ↦ hJ j u (f j) (hf j)
  have hbound (j : ℕ) : ‖h j‖ ≤ C * (2 ^ (s * j) * ‖f j‖) := (hhf j).trans_eq (by ring)
  have hsum' : Summable fun j ↦ ‖h j‖ :=
    (hsum.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  set g := ∑' j, h j
  refine ⟨g, ?_, ?_⟩
  · -- Both sides are limits of `J^s ∑_{j < N} Δⱼ u = ∑_{j < N} h j` in the tempered
    -- distributions.
    have hlim₁ : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (h j : 𝓢'(E, F))) atTop
        (𝓝 (g : 𝓢'(E, F))) := by
      have hg := hsum'.of_norm.hasSum.map (Lp.toTemperedDistributionCLM F volume p)
        (Lp.toTemperedDistributionCLM F volume p).continuous
      exact hg.tendsto_sum_nat
    have hlim₂ := ((besselPotential E F s).continuous.tendsto u).comp
      (tendsto_sum_littlewoodPaleyBlock φ u)
    refine tendsto_nhds_unique hlim₂ ?_
    convert hlim₁ using 2 with N
    simp [hh]
  · calc ‖g‖ ≤ ∑' j, ‖h j‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ ∑' j : ℕ, C * (2 ^ (s * j) * ‖f j‖) :=
        hsum'.tsum_le_tsum hbound (hsum.mul_left C)
      _ = C * ∑' j : ℕ, 2 ^ (s * j) * ‖f j‖ := tsum_mul_left

/-- **`B^s_{p,1} ⊆ H^{s,p}`.** A tempered distribution in the Besov space `B^s_{p,1}` lies in the
Bessel-potential space `H^{s,p}`. -/
theorem MemBesov.memSobolev {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p 1) : u.MemSobolev s p := by
  obtain ⟨C, -, hC⟩ := exists_besselPotential_eq_and_norm_le_of_summable (F := F) φ s
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  have hsum : Summable fun j : ℕ ↦ 2 ^ (s * j) * ‖f j‖ := by
    refine ((memℓp_gen_iff (by simp)).1 hmem).congr fun j ↦ ?_
    rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity)]
  obtain ⟨g, hg, -⟩ := hC u f hf hsum
  exact ⟨g, hg⟩

/-- **Monotonicity of the Bessel-potential scale.** `H^{s,p} ⊆ H^{s',p}` for `s' ≤ s`, for every
`1 ≤ p ≤ ∞` and every complex Banach space `F`. For `s' < s` this is the chain
`H^{s,p} ⊆ B^s_{p,∞} ⊆ B^{s'}_{p,1} ⊆ H^{s',p}`. -/
theorem MemSobolev.of_le {u : 𝓢'(E, F)} (hu : u.MemSobolev s p) {s' : ℝ} (h : s' ≤ s) :
    u.MemSobolev s' p := by
  rcases h.lt_or_eq with h | rfl
  · exact ((hu.memBesov default).of_lt h one_ne_zero).memSobolev
  · exact hu

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution TauCeti

end BesselPotentialSpace

namespace SchwartzMap

open TemperedDistribution

end SchwartzMap

namespace TauCeti.BesovSpace

open TemperedDistribution

/-- **The inclusion `B^s_{p,1} ⊆ H^{s,p}`**, as a continuous linear map from the Besov space built
from `φ` to Mathlib's Bessel-potential space. It keeps the underlying tempered distribution
(`TauCeti.BesovSpace.toDistr_toBesselPotentialSpace`). -/
def toBesselPotentialSpace : BesovSpace F φ s p 1 →L[ℂ] H^{s, p}(E, F) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := u.memBesov_toDistr.memSobolev.toBesselPotentialSpace
      map_add' u v := BesselPotentialSpace.ext (by simp)
      map_smul' c u := BesselPotentialSpace.ext (by simp) } <| by
    obtain ⟨C, -, hC⟩ := exists_besselPotential_eq_and_norm_le_of_summable (F := F) φ s
    refine ⟨C, fun u ↦ ?_⟩
    set w := u.memBesov_toDistr.memSobolev.toBesselPotentialSpace
    have hsum : Summable fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖ := by
      have h := (memℓp_gen_iff (p := 1) (by simp)).1 (lp.memℓp u.weightedBlocks)
      simpa [norm_weightedBlocks_apply] using h
    obtain ⟨g, hg, hgf⟩ := hC u.toDistr u.block (fun j ↦ (coe_block u j).symm) hsum
    -- The `Lᵖ` part of `w` is `g`, since both represent `J^s u`.
    have hwg : w.toLp = g := Lp.toTemperedDistribution_injective <| by
      simp only [← w.bessel_toDistr_eq_toLp, ← hg, w, MemSobolev.toBesselPotentialSpace_toDistr]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← BesselPotentialSpace.norm_toLp_eq]
    rw [hwg, norm_eq_tsum_rpow ENNReal.one_ne_top]
    simpa using hgf

end TauCeti.BesovSpace

namespace TemperedDistribution

open TauCeti

end TemperedDistribution

/-! ### `B^s_{2,2} = H^{s,2}` -/

namespace TemperedDistribution

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

end TauCeti.BesovSpace
