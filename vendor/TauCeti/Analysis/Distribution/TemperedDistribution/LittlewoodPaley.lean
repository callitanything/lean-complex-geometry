/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TemperedDistribution/LittlewoodPaley.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Data.Nat.Interval
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# The inhomogeneous Littlewood–Paley decomposition of a tempered distribution

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real inner product space and
let `ψ₀ = φ`, `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` (`j ≥ 1`) be the inhomogeneous Littlewood–Paley
partition built from it (`ContDiffBump.inhomogeneousLittlewoodPaley`). The **Littlewood–Paley
blocks** of a tempered distribution `u` are the Fourier multipliers

`Δⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)`,

so that `Δ₀ u` carries the frequencies of `u` in the ball of radius `φ.rOut` and `Δⱼ u` those in
the annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. Their partial sums are the low-pass truncations
`∑_{j ≤ N} Δⱼ u = 𝓕⁻ (φ (2^{-N} ·) • 𝓕 u)`, and these converge to `u`: every tempered
distribution is reconstructed from its Littlewood–Paley blocks, `u = ∑ⱼ Δⱼ u` in `𝓢'(E, F)`. This
is deduced, by duality, from the convergence of the truncations `φ (R⁻¹ ·) • f → f` of Schwartz
functions as `R → ∞` (`SchwartzMap.tendsto_smulLeftCLM_contDiffBump`).

The blocks are almost orthogonal: there is `L`, depending only on `φ`, with `Δⱼ Δₖ = 0` whenever
`|j - k| ≥ L`. The same holds between the blocks `Δⱼ` and `Δ'ₖ` built from two bump functions
`φ` and `φ'`, and so, applying `Δ'ⱼ` to the reconstruction of `u`, each block of `φ'` is a sum of
boundedly many blocks of `φ` composed with it: `Δ'ⱼ u = ∑_{j - L ≤ k < j + L} Δ'ⱼ Δₖ u`. This
is how a dyadic description of a function space is shown not to depend on the bump function.
When `φ.rOut ≤ 2 φ.rIn`, as for a bump function equal to `1` on the ball of radius `1` and
supported in the ball of radius `2`, one can take `L = 2` for a single partition, and then the
neighbouring blocks reproduce each block, `(Δ_{j-1} + Δⱼ + Δ_{j+1}) Δⱼ = Δⱼ`.
Blocks far from the spectrum of `u` vanish: if `𝓕 u` vanishes outside the closed ball of radius
`2^j R`, then `Δₖ u = 0` for `k ≥ j + L`, and if it vanishes on the open ball of radius
`2^j a`, `a > 0`, then `Δₖ u = 0` for `k + L ≤ j`, with `L` depending only on `φ` and `R`,
respectively `a`. So a distribution whose spectrum lies in the dyadic annulus
`2^j a ≤ ‖ξ‖ ≤ 2^j R` is the sum of its boundedly many blocks of index near `j`. Being Fourier
multipliers, the blocks commute with every Fourier multiplier of temperate growth, in particular
with the Bessel potentials `J^s` of Mathlib's Bessel-potential spaces.

The blocks are bounded on every `Lᵖ`, `1 ≤ p ≤ ∞`, uniformly in `j`: there is `C`, depending only
on `φ`, with `‖Δⱼ f‖_p ≤ C ‖f‖_p` for every `f ∈ Lᵖ`. The kernel `𝓕⁻ ψⱼ` of `Δⱼ` is a Schwartz
function, and for `j ≥ 1` it is the `L¹`-normalised dilate `2^{(j-1)n} 𝓕⁻ ψ₁ (2^{j-1} ·)` of the
first dyadic kernel, since `ψ_{j+1} = ψ₁ (2^{-j} ·)`; so all the kernels have `L¹` norm at most
`max ‖𝓕⁻ ψ₀‖₁ ‖𝓕⁻ ψ₁‖₁`, and Young's inequality bounds the blocks.

The same dilation makes the `k`-th moment `∫ ‖x‖ ^ k ‖𝓕⁻ ψⱼ x‖` of the kernel `O(2^{-jk})`: the
kernel lives at the spatial scale `2^{-j}`. Hence, by the first moment bound, the commutator of
`Δⱼ` with multiplication by a
`K`-Lipschitz function `f` gains one derivative,
`‖Δⱼ (f • g) - f • Δⱼ g‖_p ≤ C 2^{-j} K ‖g‖_p` for `1 ≤ p ≤ ∞`, with `C` depending only on `φ`:
the commutator gains the factor `2^{-j}` over the uniform bound `‖Δⱼ g‖_p ≤ C ‖g‖_p`, and the
estimate involves only the Lipschitz constant of `f`, not its size. This is the commutator
estimate used for paraproducts and transport equations (Bahouri–Chemin–Danchin, Lemma 2.97).

In `L²` the blocks are Fourier multipliers by the real symbols `ψⱼ`. The blocks of an `L²`
function are square summable, `∑ⱼ ‖Δⱼ f‖₂² ≤ C ‖f‖₂²`, by the `L²` Littlewood–Paley inequality
`TauCeti.exists_sum_norm_fourierMultiplierCLM_sq_le`. Conversely, if the blocks `gⱼ = Δⱼ v` of a
tempered distribution are `L²` functions, each `gⱼ` is fixed by the multiplier by the enlarged
cutoff `Ψⱼ` (`ContDiffBump.enlargedLittlewoodPaley`), which annihilates `gₖ` for `k` far above
`j`. That multiplier is self-adjoint, so `gⱼ` and `gₖ` are orthogonal, and when `∑ⱼ ‖gⱼ‖₂² < ∞`
the series `∑ⱼ gⱼ` converges in `L²`; by reconstruction its sum is `v`.

This decomposition underlies the dyadic description of Besov spaces and of the Bessel-potential
spaces `H^{s,p}`: the Besov norm of `u` is a weighted sequence norm of the `Lᵖ` norms of the
blocks `Δⱼ u`.

## Main declarations

* `TemperedDistribution.littlewoodPaleyBlock`: the Littlewood–Paley block `Δⱼ`.
* `TemperedDistribution.littlewoodPaleyLowPass`: the low-frequency truncation `Sⱼ = ∑_{k < j} Δₖ`,
  the Fourier multiplier by `φ (2^{1-j} ·)` for `j ≥ 1`
  (`littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM`), with its expression as an average
  against the dilates of the kernel `𝓕⁻ φ` (`ae_eq_integral_of_littlewoodPaleyLowPass_succ_eq`),
  whose integral is `1` (`ContDiffBump.integral_fourierInv`).
* `TemperedDistribution.tendsto_fourierMultiplierCLM_contDiffBump`: the low-pass truncations
  `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 u)` converge to `u` as `R → ∞`.
* `TemperedDistribution.tendsto_sum_littlewoodPaleyBlock`: `u = ∑ⱼ Δⱼ u` in `𝓢'(E, F)`; in
  particular `u` is determined by its blocks (`eq_of_forall_littlewoodPaleyBlock_eq`).
* `TemperedDistribution.tendsto_sum_littlewoodPaleyBlock_apply`: its tested form
  `u f = ∑ⱼ (Δⱼ u) f` for scalar Schwartz functions `f`.
* `TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock`: the Fourier transform of
  `Δⱼ u` vanishes outside the ball of radius `2^j φ.rOut`, and for `j ≥ 1` also inside the ball of
  radius `2^{j-1} φ.rIn` (`isVanishingOn_fourier_littlewoodPaleyBlock_succ`); the Fourier transform
  of a sum of blocks of index at most `n` vanishes outside the ball of radius `2^n φ.rOut`
  (`isVanishingOn_fourier_sum_littlewoodPaleyBlock`).
* `TemperedDistribution.littlewoodPaleyBlock_lineDerivOp`,
  `TemperedDistribution.littlewoodPaleyBlock_iteratedLineDerivOp`: the blocks commute with
  derivatives.
* `TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`: the blocks
  away from the spectrum vanish, and
  `TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm`: for a
  spectrum in the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+n} φ.rIn`, every block outside the
  explicit window `Δ_{j+1}, …, Δ_{j+n}` vanishes;
  `TemperedDistribution.littlewoodPaleyBlock_eq_ite_of_isVanishingOn`: a spectrum in the closed
  ball of radius `φ.rIn` gives `Δ₀ u = u` and no other block;
  `TemperedDistribution.sum_littlewoodPaleyBlock_eq_self`: a distribution with finitely many
  nonzero blocks is their sum.
* `TemperedDistribution.littlewoodPaleyBlock_eq_sum_Ico_of_hasSum`: the block `Δₖ` of a series
  whose terms have `Δₖ uⱼ = 0` unless `k - L ≤ j < k + L` is the finite sum over that window.
* `TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero`:
  blocks whose pieces have disjoint supports compose to zero.
* `TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_le_two_mul`:
  almost orthogonality with width two between the blocks of `φ` and `φ'` when
  `φ.rOut ≤ 2 φ'.rIn`, and, when `φ.rOut ≤ 2 φ.rIn`,
  `littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le` and
  `TemperedDistribution.sum_Icc_littlewoodPaleyBlock_compL_littlewoodPaleyBlock`: `Δⱼ Δₖ = 0` for
  `|j - k| ≥ 2`, and the three neighbouring blocks reproducing `Δⱼ`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_compL_eq_zero`: almost orthogonality, also
  between the blocks of two bump functions, and
  `TemperedDistribution.exists_sum_littlewoodPaleyBlock_littlewoodPaleyBlock`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_sub_sum_range_eq`: its forms for the low-pass
  truncations and their remainders.
* `TemperedDistribution.enlargedLittlewoodPaleyBlock`: the enlarged multiplier `Δ'ⱼ` by the cutoff
  `ContDiffBump.enlargedLittlewoodPaley L j`, equal to `∑_{j + 1 - L ≤ m < j + L} Δₘ`
  (`TemperedDistribution.enlargedLittlewoodPaleyBlock_eq_sum_Ico`), fixing `Δⱼ`
  (`TemperedDistribution.enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`) and annihilated
  by distant blocks
  (`TemperedDistribution.littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`).
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_sum_Ico`: each block of one bump function
  is a sum of boundedly many blocks of another, composed with it.
* `TemperedDistribution.littlewoodPaleyBlock_besselPotential_comm`,
  `TemperedDistribution.littlewoodPaleyBlock_postcomp`,
  `TemperedDistribution.littlewoodPaleyBlock_postcomp_eq_compLp`: the blocks commute with the
  Bessel potentials and with post-composition by continuous linear maps on the fiber.
* `TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight`: the blocks commute with
  translations.
* `TemperedDistribution.littlewoodPaleyBlock_apply_apply`: the blocks are symmetric for the
  pairing with Schwartz functions, `(Δⱼ u) f = u (Δⱼ f)`.
* `TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite`: a Schwartz function
  whose Fourier transform is carried by the region where `ψⱼ = 1` is its own `j`-th block and has
  no other block.
* `TemperedDistribution.littlewoodPaleyBlock_delta_zero`,
  `TemperedDistribution.littlewoodPaleyBlock_delta_zero_eq_toLp`,
  `TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta`,
  `TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_norm_le`, and
  `TemperedDistribution.littlewoodPaleyBlock_toTemperedDistribution_volume`: the blocks of the
  Dirac mass `δ₀` are the kernels `𝓕⁻ ψⱼ`, the blocks of low-frequency plane waves `𝓕⁻ δ_ξ`
  (`‖ξ‖ ≤ φ.rIn`), and the constant `1` has only the `Δ₀` block.
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le` and
  `TemperedDistribution.exists_enlargedLittlewoodPaleyBlock_eq_and_norm_le`: the blocks and
  enlarged blocks are bounded on `Lᵖ`, `1 ≤ p ≤ ∞`, uniformly in `j`; and so are the low-pass
  truncations `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 ·)`, uniformly in the scale `R ≠ 0`, by `‖𝓕⁻ φ‖₁`
  (`TemperedDistribution.exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le`), in particular the
  truncations `S_{N+1} = ∑_{j ≤ N} Δⱼ`
  (`TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_and_norm_le`).
* `SchwartzMap.littlewoodPaleyBlock` and `SchwartzMap.littlewoodPaleyLowPass`: the blocks `Δⱼ` and
  truncations `Sⱼ` on Schwartz functions, which extend to the operators on tempered distributions
  (`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass`), have spectra in balls
  (`SchwartzMap.isVanishingOn_fourier_littlewoodPaleyLowPass`), and are bounded on `Lᵖ` uniformly
  in `j` (`SchwartzMap.eLpNorm_littlewoodPaleyLowPass_le`).
* `TemperedDistribution.littlewoodPaleyBlockLp` and
  `TemperedDistribution.toTemperedDistribution_littlewoodPaleyBlockLp`: the blocks as bounded
  operators on `Lᵖ`, `1 ≤ p ≤ ∞`.
* `TemperedDistribution.littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM`: on a function in
  `Lᵖ ∩ L²`, the block in `Lᵖ` agrees almost everywhere with the `L²` Fourier multiplier with
  symbol `ψⱼ`.
* `TemperedDistribution.littlewoodPaleyBlock_mem_closure_range_schwartz_toLp`: the blocks preserve
  the `Lᵖ` closure of the Schwartz functions.
* `TemperedDistribution.ae_eq_convolution_of_littlewoodPaleyBlock_eq`: on `Lᵖ`, the block `Δⱼ` is
  convolution with `𝓕⁻ ψⱼ`.
* `TemperedDistribution.exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le`: the commutator of
  `Δⱼ` with a Lipschitz function is `O(2^{-j})` on `Lᵖ`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_le`: Bernstein's inequality
  `‖Δⱼ u‖_r ≤ C 2^{j n (1/p - 1/r)} ‖Δⱼ u‖_p` for `p ≤ r`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_sum_norm_sq_le`: the blocks of an
  `L²` function are square summable in `L²`.
* `TemperedDistribution.exists_inner_eq_zero_of_littlewoodPaleyBlock_eq`: `L²` blocks with indices
  far apart are orthogonal, also for blocks of two distributions built from two bump functions.
* `TemperedDistribution.exists_eq_and_norm_sq_le_of_littlewoodPaleyBlock_eq`: a tempered
  distribution whose blocks are square-summable `L²` functions is an `L²` function.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2 and Lemma 2.97 (the commutator estimate).
-/

public section

open Filter Topology
open FourierTransform
open scoped SchwartzMap LineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The **Littlewood–Paley block** `Δⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)` of a tempered distribution, the Fourier
multiplier by the `j`-th piece `ψⱼ` of the inhomogeneous Littlewood–Paley partition built from
`φ`. -/
noncomputable def littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)

variable (φ : ContDiffBump (0 : E))

/-- Unfolding `TemperedDistribution.littlewoodPaleyBlock`. -/
theorem littlewoodPaleyBlock_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyBlock F φ j =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :=
  (rfl)

/-- Unfolding `TemperedDistribution.littlewoodPaleyBlock` on a tempered distribution. -/
theorem littlewoodPaleyBlock_apply (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) u :=
  (rfl)

variable (F) in
/-- The **low-frequency truncation** `Sⱼ = ∑_{k < j} Δₖ`, the sum of the Littlewood–Paley blocks of
index below `j`. For `j ≥ 1` it is the Fourier multiplier by `φ (2^{1-j} ·)`
(`TemperedDistribution.littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM`), and `S₀ = 0`. These
are the truncations from which Bony's paraproducts are built. -/
noncomputable def littlewoodPaleyLowPass (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k

theorem littlewoodPaleyLowPass_def (j : ℕ) :
    littlewoodPaleyLowPass F φ j = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k :=
  (rfl)

/-- `S_{j+1} = ∑_{k ≤ j} Δₖ` is the Fourier multiplier by `φ (2^{-j} ·)`. -/
theorem littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      fourierMultiplierCLM F fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := by
  simp_rw [littlewoodPaleyLowPass_def, littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [← fourierMultiplierCLM_sum F
    fun k _ ↦ φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k]
  simp_rw [← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]

/-- **Convergence of the low-pass truncations.** For every tempered distribution `u`, the
truncations `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 u)` converge to `u` along any family of scales `R → ∞`. -/
theorem tendsto_fourierMultiplierCLM_contDiffBump {α : Type*} {l : Filter α} {R : α → ℝ}
    (hR : Tendsto R l atTop) (u : 𝓢'(E, F)) :
    Tendsto (fun a ↦ fourierMultiplierCLM F (fun ξ ↦ (φ ((R a)⁻¹ • ξ) : ℂ)) u) l (𝓝 u) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  simp only [fourierMultiplierCLM_apply_apply]
  have h := ((map_continuous u).tendsto _).comp <|
    ((fourierCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump hR φ (𝓕⁻ f))
  rwa [fourierCLM_apply, FourierTransform.fourier_fourierInv_eq] at h

/-- **Littlewood–Paley reconstruction.** Every tempered distribution is the limit in `𝓢'(E, F)`
of the partial sums of its Littlewood–Paley blocks: `u = ∑ⱼ Δⱼ u`. -/
theorem tendsto_sum_littlewoodPaleyBlock (u : 𝓢'(E, F)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) atTop (𝓝 u) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [← _root_.sum_apply, ← littlewoodPaleyLowPass_def,
    littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM]
  exact tendsto_fourierMultiplierCLM_contDiffBump φ
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) u

/-- A tempered distribution is determined by its Littlewood–Paley blocks. -/
theorem eq_of_forall_littlewoodPaleyBlock_eq {u v : 𝓢'(E, F)}
    (h : ∀ j, littlewoodPaleyBlock F φ j u = littlewoodPaleyBlock F φ j v) : u = v :=
  tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ u) <| by
    simpa only [h] using tendsto_sum_littlewoodPaleyBlock φ v

/-- The Littlewood–Paley blocks commute with every Fourier multiplier of temperate growth. -/
theorem littlewoodPaleyBlock_fourierMultiplierCLM_comm {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (fourierMultiplierCLM F g u) =
      fourierMultiplierCLM F g (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hg
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hg, mul_comm]

/-- The Littlewood–Paley blocks commute with the Bessel potentials `J^s`. -/
theorem littlewoodPaleyBlock_besselPotential_comm (s : ℝ) (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (besselPotential E F s u) =
      besselPotential E F s (littlewoodPaleyBlock F φ j u) := by
  simp only [besselPotential]
  exact littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (by fun_prop) j u

section Lp

open MeasureTheory
open scoped ENNReal NNReal

/-- **The Littlewood–Paley blocks are bounded on `Lᵖ` uniformly in `j`.** There is `C`, depending
only on `φ`, such that for every `1 ≤ p ≤ ∞`, every `j` and every `f ∈ Lᵖ`, the block `Δⱼ f` is a
function in `Lᵖ` with `‖Δⱼ f‖_p ≤ C ‖f‖_p`. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F] :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  -- The kernels `𝓕⁻ ψⱼ` are bounded in `L¹`: this is the zeroth moment bound.
  obtain ⟨C, hC⟩ := φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 0
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  have hK : ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖ ≤ C := by
    simpa using hC j
  obtain ⟨g, hg, hgf⟩ :=
    exists_fourierMultiplierCLM_eq_and_norm_le (φ.inhomogeneousLittlewoodPaleySchwartz j) f
  rw [φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg f))⟩

section L2

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end L2

end Lp

end TemperedDistribution

namespace SchwartzMap

open MeasureTheory
open scoped ENNReal

variable (φ : ContDiffBump (0 : E))

variable [CompleteSpace F]

end SchwartzMap
