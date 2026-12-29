/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/ZeroAtInfty.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.ZeroAtInftyRepresentative
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The bounded Sobolev embeddings of `H^s(ℝⁿ)` into `C₀` and `C^k`

Let `E` be a finite-dimensional real inner product space of dimension `n` and `F` a complex Hilbert
space. An element `u` of the Bessel-potential space `H^s(E, F) = H^{s,2}(E, F)` with `s > n / 2` is
an `L²` function with a unique continuous representative, which vanishes at infinity and is `C^k`
when `s > k + n / 2` (`TemperedDistribution.MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq`,
`TemperedDistribution.MemSobolev.contDiff_of_ae_eq`). This file bundles these embeddings as
bounded operators.

* `BesselPotentialSpace.toZeroAtInfty`: the **Sobolev embedding** `H^s(E, F) →L[ℂ] C₀(E, F)` for
  `s > n / 2`, sending `u` to its continuous representative, and `BesselPotentialSpace.toBCF` is
  the same embedding into the bounded continuous functions. Its image is `C^k` for
  `s > k + n / 2`, with derivatives of order at most `k` bounded by a constant times `‖u‖_{H^s}`.
  The value `u x` of the continuous representative is jointly continuous in `u` and `x`
  (`BesselPotentialSpace.continuous_toZeroAtInfty_apply`). For `s > 1 + n / 2` the continuous
  representative of `u` is moreover Lipschitz, with constant a multiple of `‖u‖_{H^s}`
  (`BesselPotentialSpace.exists_lipschitzWith_toZeroAtInfty`), and its derivative at `x` is
  jointly continuous in `u` and `x` (`BesselPotentialSpace.continuous_fderiv_toZeroAtInfty`).
  It turns multiplication by a Schwartz function `φ` into pointwise multiplication
  (`BesselPotentialSpace.toZeroAtInfty_smulLeftCLM_apply`). A continuous function representing
  `u` is bounded by the sup norm of this embedding
  (`BesselPotentialSpace.norm_le_norm_toZeroAtInfty_of_ae_eq`).
* `BesselPotentialSpace.smulLeftContDiffMapSupportedIn`: for a Schwartz function `φ` with
  topological support in a compact set `K` and `s > k + n / 2`, the bounded operator
  `H^s(E, F) →L[ℂ] 𝓓^{k}_{K}(E, F)` sending `u` to the continuous representative of `φ u`. The
  target is Mathlib's space of `C^k` functions vanishing outside `K`, with the topology of uniform
  convergence of all derivatives of order at most `k`.

For a finite-dimensional fibre `F` the second operator is compact
(`BesselPotentialSpace.isCompactOperator_smulLeftContDiffMapSupportedIn`).

Along a `Cⁿ` family `U : P → H^s(E, F)` with `s > n + dim E / 2`, the continuous representatives
are `Cⁿ` jointly in the parameter and the point: `p ↦ u_p (g p)` is `Cⁿ` for every `Cⁿ` map `g`
(`ContDiff.toZeroAtInfty_apply`). This follows from the regularity of evaluation on spaces of
`C^n` functions with derivatives bounded by the norm
(`TauCeti.contDiffOn_apply_of_forall_norm_iteratedFDeriv_le`). The parameter derivative of the
continuous representatives of a real family differentiable in `H^s` again lies in `H^s`
(`BesselPotentialSpace.fderiv_apply_mem_realSobolevFunctions`).

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 6 (the Sobolev embedding `H_s ⊆ C^k` for `s > k + n / 2`).
-/

public section

noncomputable section

open MeasureTheory Module Set TemperedDistribution Filter TopologicalSpace
open scoped SchwartzMap BesselPotentialSpace ZeroAtInfty Distributions BoundedContinuousFunction
open scoped ContDiff NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace BesselPotentialSpace

open TauCeti (nonneg_of_finrank_lt_two_mul)

variable {s r : ℝ}

/-! ### The Sobolev embedding into `C₀` -/

/-- An element of `H^s`, `s > dim E / 2`, has a continuous representative vanishing at
infinity. -/
private theorem exists_inclusionLp_ae_eq (h0 : 0 ≤ s) (hs : finrank ℝ E < 2 * s)
    (u : H^{s}(E, F)) : ∃ g : C₀(E, F), inclusionLp h0 u =ᵐ[volume] g :=
  MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq hs (memSobolev_inclusionLp h0 u)

/-- The continuous representative of an element of `H^s`, `s > dim E / 2`, as a linear map. -/
private def toZeroAtInftyₗ (hs : finrank ℝ E < 2 * s) : H^{s}(E, F) →ₗ[ℂ] C₀(E, F) :=
  TauCeti.zeroAtInftyRepresentativeₗ (exists_inclusionLp_ae_eq (nonneg_of_finrank_lt_two_mul hs) hs)
    (fun u v ↦ by simpa only [map_add] using Lp.coeFn_add (inclusionLp _ u) (inclusionLp _ v))
    (fun c u ↦ by simpa only [map_smul] using Lp.coeFn_smul c (inclusionLp _ u))

private theorem coeFn_inclusionLp_ae_eq_toZeroAtInftyₗ (h0 : 0 ≤ s) (hs : finrank ℝ E < 2 * s)
    (u : H^{s}(E, F)) : inclusionLp h0 u =ᵐ[volume] toZeroAtInftyₗ hs u :=
  TauCeti.ae_eq_zeroAtInftyRepresentativeₗ (exists_inclusionLp_ae_eq h0 hs) _ _ u

/-- The derivatives of order at most `k` of a continuous representative of `u ∈ H^s`,
`s > k + dim E / 2`, are bounded by a constant times `‖u‖_{H^s}`. -/
private theorem exists_norm_iteratedFDeriv_le_of_ae_eq (h0 : 0 ≤ s) {k : ℕ}
    (hk : finrank ℝ E < 2 * (s - k)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : H^{s}(E, F)) {g : E → F}, Continuous g →
      inclusionLp h0 u =ᵐ[volume] g → ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    TemperedDistribution.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace (F := F) hk
  refine ⟨C, hC, fun u g hg hug j hj x ↦ ?_⟩
  exact (hbound (memSobolev_inclusionLp h0 u) hg hug j hj x).trans_eq
    (by rw [toBesselPotentialSpace_memSobolev_inclusionLp])

/-- **The Sobolev embedding `H^s(E, F) →L[ℂ] C₀(E, F)`** for `s > dim E / 2`: the bounded linear
map sending an element of the Bessel-potential space `H^s` to its unique representative that is
continuous and vanishes at infinity (`BesselPotentialSpace.toZeroAtInfty_eq_iff`). -/
def toZeroAtInfty (hs : finrank ℝ E < 2 * s) : H^{s}(E, F) →L[ℂ] C₀(E, F) :=
  (toZeroAtInftyₗ hs).mkContinuousOfExistsBound <| by
    have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs
    obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_le_of_ae_eq (F := F) h0 (k := 0)
      (by simpa using hs)
    refine ⟨C, fun u ↦ ?_⟩
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    simpa using hbound u (toZeroAtInftyₗ hs u).continuous
      (coeFn_inclusionLp_ae_eq_toZeroAtInftyₗ h0 hs u) 0 le_rfl x

/-- Above the continuous Sobolev embedding threshold, point evaluation of any coordinate is
continuous on the product of Bessel-potential spaces. -/
theorem continuous_toZeroAtInfty_piLp_apply {ι : Type*}
    (hs : finrank ℝ E < 2 * s) (i : ι) (x : E) :
    Continuous fun u : PiLp 2 (fun _ : ι ↦ H^{s}(E, F)) ↦ toZeroAtInfty hs (u i) x :=
  ((ZeroAtInftyContinuousMap.evalCLM ℂ x ∘L toZeroAtInfty hs).continuous.comp
    (PiLp.continuous_apply 2 _ i)).congr fun _ ↦ by simp

section ZeroAtInfty

variable {hs : finrank ℝ E < 2 * s}

/-- The Sobolev embedding sends `u ∈ H^s` to a representative of the `L²` function `u`. -/
theorem coeFn_inclusionLp_ae_eq_toZeroAtInfty (h0 : 0 ≤ s) (u : H^{s}(E, F)) :
    inclusionLp h0 u =ᵐ[volume] toZeroAtInfty hs u :=
  coeFn_inclusionLp_ae_eq_toZeroAtInftyₗ h0 hs u

/-- The Sobolev embedding of `u ∈ H^s` is the only function in `C₀` representing the `L²`
function `u`. -/
theorem toZeroAtInfty_eq_iff (h0 : 0 ≤ s) (u : H^{s}(E, F)) (g : C₀(E, F)) :
    toZeroAtInfty hs u = g ↔ inclusionLp h0 u =ᵐ[volume] g :=
  TauCeti.zeroAtInftyRepresentativeₗ_eq_iff (exists_inclusionLp_ae_eq h0 hs) _ _ u g

/-- The Sobolev embedding depends only on the underlying tempered distribution, not on the order
of the Bessel-potential space it is taken in. -/
theorem toZeroAtInfty_congr {hr : finrank ℝ E < 2 * r} {u : H^{s}(E, F)} {v : H^{r}(E, F)}
    (h : u.toDistr = v.toDistr) : toZeroAtInfty hs u = toZeroAtInfty hr v := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs
  have hr0 : 0 ≤ r := nonneg_of_finrank_lt_two_mul hr
  have huv : inclusionLp h0 u = inclusionLp hr0 v := by
    rw [inclusionLp_eq_iff, toTemperedDistribution_inclusionLp, h]
  rw [toZeroAtInfty_eq_iff h0, huv]
  exact coeFn_inclusionLp_ae_eq_toZeroAtInfty hr0 v

/-- The Sobolev embedding is injective. -/
theorem toZeroAtInfty_injective :
    Function.Injective (toZeroAtInfty hs : H^{s}(E, F) → C₀(E, F)) := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs
  intro u v huv
  refine inclusionLp_injective h0 (Lp.ext ?_)
  filter_upwards [coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs) h0 u,
    coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs) h0 v] with x hu hv
  rw [hu, hv, huv]

/-- On Schwartz functions the Sobolev embedding is the inclusion `𝓢(E, F) ⊆ C₀(E, F)`. -/
@[simp]
theorem toZeroAtInfty_toBesselPotentialSpaceCLM (f : 𝓢(E, F)) :
    toZeroAtInfty hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) = f.toZeroAtInfty := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs
  rw [toZeroAtInfty_eq_iff h0, inclusionLp_toBesselPotentialSpaceCLM]
  filter_upwards [f.coeFn_toLp two_ne_zero volume] with x hx
  rw [hx, SchwartzMap.toZeroAtInfty_apply]

end ZeroAtInfty

/-- **Sobolev embedding into `C^k`.** The Sobolev embedding of `u ∈ H^s`, `s > k + dim E / 2`, is
`k` times continuously differentiable. -/
theorem contDiff_toZeroAtInfty {k : ℕ} (hk : finrank ℝ E + 2 * k < 2 * s) (u : H^{s}(E, F)) :
    ContDiff ℝ k (toZeroAtInfty (by linarith) u) := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul (E := E) (by linarith)
  exact MemSobolev.contDiff_of_ae_eq (by linarith) (memSobolev_inclusionLp h0 u)
    (toZeroAtInfty _ u).continuous (coeFn_inclusionLp_ae_eq_toZeroAtInfty h0 u)

/-- If an indexed family has the same underlying distributions in every higher Sobolev order,
one common order has smooth continuous representatives in all coordinates. -/
theorem exists_contDiff_toZeroAtInfty_of_forall_toDistr_eq {ι : Type*}
    (u : ι → H^{s}(E, F)) (v : (t : ℝ) → s ≤ t → ι → H^{t}(E, F))
    (hv : ∀ t h i, (v t h i).toDistr = (u i).toDistr) :
    ∃ (t : ℝ) (hst : s ≤ t) (ht : finrank ℝ E < 2 * t),
      ∀ i, ContDiff ℝ ∞ (toZeroAtInfty ht (v t hst i)) := by
  let T (k : ℕ) : ℝ := max s (finrank ℝ E + k + 1)
  have hst (k : ℕ) : s ≤ T k := le_max_left _ _
  have hTk (k : ℕ) : finrank ℝ E + 2 * (k : ℝ) < 2 * T k := by
    have hle := le_max_right s ((finrank ℝ E : ℝ) + k + 1)
    have hdim : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
    dsimp only [T]
    linarith [hle, hdim]
  have hT (k : ℕ) : (finrank ℝ E : ℝ) < 2 * T k := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith [hTk k, hk]
  refine ⟨T 0, hst 0, hT 0, fun i ↦ contDiff_infty.2 fun k ↦ ?_⟩
  rw [toZeroAtInfty_congr (hr := hT k) (v := v (T k) (hst k) i)
    ((hv (T 0) (hst 0) i).trans (hv (T k) (hst k) i).symm)]
  exact contDiff_toZeroAtInfty (hTk k) _

/-! ### The embedding into `C^k` functions with a fixed compact support -/

variable {k : ℕ} {φ : 𝓢(E, ℂ)} {K : Compacts E}

/-! ### The Sobolev embedding along smooth families -/

end BesselPotentialSpace
