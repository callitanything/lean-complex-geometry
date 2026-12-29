/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/FunctionalSpaces/BesovSpace/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Inhomogeneous Besov spaces

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real inner product space and let
`Δⱼ` (`j ≥ 0`) be the inhomogeneous Littlewood–Paley blocks built from it
(`TemperedDistribution.littlewoodPaleyBlock`). For `s : ℝ` and `1 ≤ p, q ≤ ∞`, the
**inhomogeneous Besov space** `B^s_{p,q}` consists of the tempered distributions `u` whose blocks
`Δⱼ u` are `Lᵖ` functions with

`‖u‖_{B^s_{p,q}} = ‖(2^{js} ‖Δⱼ u‖_p)ⱼ‖_{ℓ^q} < ∞`.

The parameter `s` measures smoothness, `p` integrability and `q` is a fine index; for
`p = q = ∞` this is the Hölder–Zygmund scale `𝒞^s = B^s_{∞,∞}`. The definition is relative to the
chosen bump function `φ`, though the space itself does not depend on it (see
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfBump`); embeddings in the indices and
comparisons with `Lᵖ` are in `TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding`.

We encode the norm through the sequence of weighted blocks `(2^{js} Δⱼ u)ⱼ`, an element of the
normed space `ℓ^q(ℕ, Lᵖ)`. A tempered distribution is determined by its blocks
(`TemperedDistribution.eq_of_forall_littlewoodPaleyBlock_eq`) and an `Lᵖ` function by its
tempered distribution, so this sequence is an injective linear image of `u`; the Besov norm is the
norm it induces. As in Mathlib's `BesselPotentialSpace`, an element of the bundled space stores
both its tempered distribution and this `Lᵖ` data.

## Main declarations

* `TemperedDistribution.MemBesov φ s p q u`: the unbundled predicate `u ∈ B^s_{p,q}`, and its
  characterisation `TemperedDistribution.memBesov_iff` by `Lᵖ` blocks with weighted `ℓ^q` norms;
  `TemperedDistribution.memBesov_iff_memℓp` is the same test for blocks already known to be `Lᵖ`
  functions.
* `TauCeti.BesovSpace F φ s p q`: the bundled space, a complex normed space whose elements carry
  their tempered distribution `toDistr` and weighted blocks `weightedBlocks`. The weighted blocks
  form a linear isometry `TauCeti.BesovSpace.weightedBlocksₗᵢ` into `ℓ^q(ℕ, Lᵖ)`.
* `TauCeti.BesovSpace.block`: the block `Δⱼ u` as an `Lᵖ` function (with linear-map form
  `TauCeti.BesovSpace.blockₗ`), with `TauCeti.BesovSpace.norm_eq_tsum_rpow` and
  `TauCeti.BesovSpace.hasSum_norm` (`q < ∞`) and `TauCeti.BesovSpace.norm_eq_ciSup` (`q = ∞`)
  expressing the norm through the blocks, with their forms
  `TauCeti.BesovSpace.norm_eq_of_block_eq_zero` (a single nonzero block,
  `‖u‖ = 2^{ms} ‖Δₘ u‖_p`), `TauCeti.BesovSpace.norm_rpow_eq_sum_of_block_eq_zero` and
  `TauCeti.BesovSpace.norm_eq_sup'_of_block_eq_zero` (finitely many nonzero blocks), and the
  single-block bounds `TauCeti.BesovSpace.rpow_mul_norm_block_le` and
  `TauCeti.BesovSpace.norm_block_le`, and the block-norm sum at negative regularity
  `TauCeti.BesovSpace.sum_norm_block_le_of_neg`; conversely
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq` bounds the norm of a
  distribution by any `ℓ^q` majorant of its weighted block norms, and
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le` by a
  uniform bound on them in `B^s_{p,∞}`; `TauCeti.BesovSpace.weightedBlockNorms` is the sequence of
  weighted block norms as an element of `ℓ^q`.
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_block`: a tempered distribution whose
  blocks are `L^{p'}` functions with weighted norms `2^{js'} ‖Δⱼ w‖_{p'} ≤ B 2^{js} ‖Δⱼ u‖_p` for
  some `u ∈ B^s_{p,q}` lies in `B^{s'}_{p',q}`, with norm at most `B ‖u‖`.
* `TauCeti.BesovSpace.toDistrCLM` and `TauCeti.BesovSpace.toDistrCLM_injective`: for `1 ≤ q`, the
  continuous injective inclusion of `B^s_{p,q}` in the tempered distributions, and the instance
  `CompleteSpace (TauCeti.BesovSpace F φ s p q)`: `B^s_{p,q}` is a Banach space.
* `TauCeti.BesovSpace.mkContinuousOfHasSum₂`: bundles a bilinear series of `Lʳ` pieces whose sums in
  `𝓢'(E, F)` belong to `B^γ_{r,q}` as a continuous bilinear map.
* `TauCeti.BesovSpace.continuous_block`: each block depends continuously on the element.
* `TauCeti.BesovSpace.block_eq_fourierMultiplierCLM`: the blocks of an `L²` element of
  `B^s_{2,q}` are its `L²` Fourier multiplier blocks.
* `TauCeti.BesovSpace.tendsto_rpow_mul_norm_block`: for `q < ∞` the weighted blocks vanish at high
  frequency, and `TauCeti.BesovSpace.isClosed_setOf_tendsto_rpow_mul_norm_block`: the set of
  elements with vanishing high-frequency weighted blocks is closed in `B^s_{p,q}`.
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero`: an `Lᵖ`
  function whose blocks vanish from some index on lies in `B^s_{p,∞}`.
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_eq`: a Schwartz function whose Fourier transform
  is carried by the region where `ψⱼ = 1` lies in every Besov space, with norm `2^{js} ‖u‖_p`;
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_eq_of_norm_le` is the low-frequency case `j = 0`,
  where the norm is `‖u‖_p` for every `s`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Definition 2.68.
* H. Triebel, *Theory of Function Spaces*, Section 2.3; completeness and the embedding in the
  tempered distributions are in Section 2.3.3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

section MemBesov

variable (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A tempered distribution `u` lies in the **inhomogeneous Besov space** `B^s_{p,q}` built from the
Littlewood–Paley partition of `φ` if its weighted blocks `2^{js} Δⱼ u` are `Lᵖ` functions forming
an `ℓ^q` sequence. See `TemperedDistribution.memBesov_iff` for the formulation with the unweighted
blocks. -/
def MemBesov (u : 𝓢'(E, F)) : Prop :=
  ∃ v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q,
    ∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j u

variable {φ s p q}

/-- `u ∈ B^s_{p,q}` exactly when every Littlewood–Paley block `Δⱼ u` is an `Lᵖ` function `fⱼ` and
the sequence `2^{js} ‖fⱼ‖_p` lies in `ℓ^q`. -/
theorem memBesov_iff {u : 𝓢'(E, F)} :
    u.MemBesov φ s p q ↔ ∃ f : ℕ → Lp F p (volume : Measure E),
      (∀ j, littlewoodPaleyBlock F φ j u = f j) ∧
        Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • v j, fun j ↦ ?_,
      (lp.memℓp v).norm.mono fun j ↦ le_of_eq ?_⟩
    · rw [Lp.toTemperedDistribution_smul, hv,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
        Complex.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
  · rintro ⟨f, hf, hmem⟩
    refine ⟨⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j, hmem.mono fun j ↦ le_of_eq ?_⟩,
      fun j ↦ ?_⟩
    · rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
    · -- The `j`-th entry of the anonymous `lp` element is `2^{js} • f j` by definition: `lp`
      -- coerces through `Subtype.val` and has no lemma evaluating an anonymous constructor.
      rw [hf j]
      exact Lp.toTemperedDistribution_smul _ (f j)

end MemBesov

end TemperedDistribution

namespace TauCeti

open TemperedDistribution

variable (F) in
/-- The **inhomogeneous Besov space** `B^s_{p,q}` built from the Littlewood–Paley partition of the
bump function `φ`: the tempered distributions `u` whose weighted Littlewood–Paley blocks
`2^{js} Δⱼ u` are `Lᵖ` functions forming an `ℓ^q` sequence. An element stores both `u` and this
sequence, which determine each other. For `1 ≤ q` it is a normed space with
`‖u‖ = ‖(2^{js} ‖Δⱼ u‖_p)ⱼ‖_{ℓ^q}`. -/
structure BesovSpace (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The underlying tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- The weighted Littlewood–Paley blocks `(2^{js} Δⱼ u)ⱼ`, an `ℓ^q` sequence of `Lᵖ`
  functions. -/
  weightedBlocks : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q
  /-- The `j`-th weighted block is the `j`-th Littlewood–Paley block of `toDistr`, multiplied
  by `2^{js}`. -/
  coe_weightedBlocks_apply : ∀ j : ℕ, (weightedBlocks j : 𝓢'(E, F)) =
    (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j toDistr

namespace BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The tempered distribution of an element of `B^s_{p,q}` lies in `B^s_{p,q}`. -/
theorem memBesov_toDistr (u : BesovSpace F φ s p q) : u.toDistr.MemBesov φ s p q :=
  ⟨u.weightedBlocks, u.coe_weightedBlocks_apply⟩

/-- An element of a Besov space is determined by its tempered distribution. -/
@[ext]
theorem ext {u v : BesovSpace F φ s p q} (h : u.toDistr = v.toDistr) : u = v := by
  obtain ⟨u, a, ha⟩ := u
  obtain ⟨v, b, hb⟩ := v
  obtain rfl : u = v := h
  obtain rfl : a = b := lp.ext <| funext fun j ↦
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ha, hb]
  rfl

/-- An element of a Besov space is determined by its weighted Littlewood–Paley blocks. -/
theorem weightedBlocks_injective :
    Function.Injective (weightedBlocks : BesovSpace F φ s p q → _) := by
  intro u v h
  ext1
  refine eq_of_forall_littlewoodPaleyBlock_eq φ fun j ↦ smul_right_injective _
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos (s * j)).ne') ?_
  simp only [← coe_weightedBlocks_apply, h]

instance : Zero (BesovSpace F φ s p q) where
  zero := ⟨0, 0, fun j ↦ by simp⟩

instance : Add (BesovSpace F φ s p q) where
  add u v := ⟨u.toDistr + v.toDistr, u.weightedBlocks + v.weightedBlocks, fun j ↦ by
    simp [smul_add, ← u.coe_weightedBlocks_apply, ← v.coe_weightedBlocks_apply]⟩

instance : Neg (BesovSpace F φ s p q) where
  neg u := ⟨-u.toDistr, -u.weightedBlocks, fun j ↦ by
    simp [← u.coe_weightedBlocks_apply]⟩

instance : Sub (BesovSpace F φ s p q) where
  sub u v := ⟨u.toDistr - v.toDistr, u.weightedBlocks - v.weightedBlocks, fun j ↦ by
    simp [smul_sub, ← u.coe_weightedBlocks_apply, ← v.coe_weightedBlocks_apply]⟩

instance : SMul ℂ (BesovSpace F φ s p q) where
  smul c u := ⟨c • u.toDistr, c • u.weightedBlocks, fun j ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply,
      map_smul, smul_comm]⟩

instance : SMul ℕ (BesovSpace F φ s p q) where
  smul n u := (n : ℂ) • u

instance : SMul ℤ (BesovSpace F φ s p q) where
  smul n u := (n : ℂ) • u

@[simp]
theorem toDistr_zero : (0 : BesovSpace F φ s p q).toDistr = 0 := (rfl)

@[simp]
theorem toDistr_add (u v : BesovSpace F φ s p q) : (u + v).toDistr = u.toDistr + v.toDistr :=
  (rfl)

@[simp]
theorem weightedBlocks_add (u v : BesovSpace F φ s p q) :
    (u + v).weightedBlocks = u.weightedBlocks + v.weightedBlocks := (rfl)

@[simp]
theorem toDistr_neg (u : BesovSpace F φ s p q) : (-u).toDistr = -u.toDistr := (rfl)

@[simp]
theorem toDistr_sub (u v : BesovSpace F φ s p q) : (u - v).toDistr = u.toDistr - v.toDistr :=
  (rfl)

@[simp]
theorem toDistr_smul (c : ℂ) (u : BesovSpace F φ s p q) : (c • u).toDistr = c • u.toDistr :=
  (rfl)

@[simp]
theorem weightedBlocks_smul (c : ℂ) (u : BesovSpace F φ s p q) :
    (c • u).weightedBlocks = c • u.weightedBlocks := (rfl)

@[simp]
theorem toDistr_nsmul (n : ℕ) (u : BesovSpace F φ s p q) : (n • u).toDistr = n • u.toDistr :=
  Nat.cast_smul_eq_nsmul ℂ n u.toDistr

@[simp]
theorem toDistr_zsmul (n : ℤ) (u : BesovSpace F φ s p q) : (n • u).toDistr = n • u.toDistr :=
  Int.cast_smul_eq_zsmul ℂ n u.toDistr

instance : AddCommGroup (BesovSpace F φ s p q) :=
  fast_instance% Function.Injective.addCommGroup toDistr (fun _ _ ↦ ext) toDistr_zero
    toDistr_add toDistr_neg toDistr_sub (fun u n ↦ toDistr_nsmul n u) fun u n ↦ toDistr_zsmul n u

instance : Module ℂ (BesovSpace F φ s p q) :=
  fast_instance% Function.Injective.module ℂ
    (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : BesovSpace F φ s p q →+ 𝓢'(E, F))
    (fun _ _ ↦ ext) toDistr_smul

variable (F φ s p q) in
/-- The weighted Littlewood–Paley blocks `u ↦ (2^{js} Δⱼ u)ⱼ`, as an injective linear map into
`ℓ^q(ℕ, Lᵖ)`. -/
def weightedBlocksₗ :
    BesovSpace F φ s p q →ₗ[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q where
  toFun := weightedBlocks
  map_add' := weightedBlocks_add
  map_smul' := weightedBlocks_smul

/-- The Littlewood–Paley block `Δⱼ u` of an element of a Besov space, as an `Lᵖ` function. -/
def block (u : BesovSpace F φ s p q) (j : ℕ) : Lp F p (volume : Measure E) :=
  (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • u.weightedBlocks j

/-- The `Lᵖ` function `u.block j` is the Littlewood–Paley block `Δⱼ u`. -/
@[simp]
theorem coe_block (u : BesovSpace F φ s p q) (j : ℕ) :
    (u.block j : 𝓢'(E, F)) = littlewoodPaleyBlock F φ j u.toDistr := by
  rw [block, Lp.toTemperedDistribution_smul, coe_weightedBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

theorem weightedBlocks_apply (u : BesovSpace F φ s p q) (j : ℕ) :
    u.weightedBlocks j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • u.block j := by
  rw [block, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

theorem norm_weightedBlocks_apply (u : BesovSpace F φ s p q) (j : ℕ) :
    ‖u.weightedBlocks j‖ = 2 ^ (s * j) * ‖u.block j‖ := by
  rw [weightedBlocks_apply, norm_smul, Complex.norm_of_nonneg (by positivity)]

section Normed

variable [Fact (1 ≤ q)]

instance : NormedAddCommGroup (BesovSpace F φ s p q) :=
  fast_instance% NormedAddCommGroup.induced _ _ (weightedBlocksₗ F φ s p q)
    (by exact weightedBlocks_injective)

/-- The Besov norm of `u` is the `ℓ^q(ℕ, Lᵖ)` norm of its weighted blocks. -/
@[simp]
theorem norm_weightedBlocks (u : BesovSpace F φ s p q) : ‖u.weightedBlocks‖ = ‖u‖ := by rfl

/-- For `q < ∞` the Besov norm is `(∑ⱼ (2^{js} ‖Δⱼ u‖_p)^q)^{1/q}`. -/
theorem norm_eq_tsum_rpow (hq : q ≠ ∞) (u : BesovSpace F φ s p q) :
    ‖u‖ = (∑' j : ℕ, (2 ^ (s * j) * ‖u.block j‖) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [← norm_weightedBlocks,
    lp.norm_eq_tsum_rpow (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)]
  simp_rw [norm_weightedBlocks_apply]

end Normed

section Complete

/-!
### Completeness and the embedding in the tempered distributions

The Bessel potential `J^{s-1}` maps `B^s_{p,q}` boundedly into `Lᵖ`. On the `j`-th block it acts
with norm `O(2^{j(s-1)})`, by
`TemperedDistribution.exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le`, so the series
`∑ⱼ J^{s-1} Δⱼ u` converges absolutely in `Lᵖ`
(`TauCeti.exists_hasSum_and_norm_le_of_two_rpow_mul_le`). Hence `u = J^{1-s} (J^{s-1} u)`
depends continuously on `u`, and the limit of a Cauchy sequence `uₙ` in `B^s_{p,q}` is `J^{1-s}`
of the `Lᵖ` limit of the `J^{s-1} uₙ`.
-/

open Filter Topology

variable [Fact (1 ≤ q)]

end Complete

section BandLimited

end BandLimited

section SingleBlock

variable [Fact (1 ≤ q)]

end SingleBlock

section BilinearSeries

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {γ : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
  (term : ℕ → X →ₗ[ℂ] Y →ₗ[ℂ] Lp F r (volume : Measure E))
  {C : ℝ} (hC : ∀ x y, ∃ w : BesovSpace F φ γ r q,
    HasSum (fun j ↦ (term j x y : 𝓢'(E, F))) w.toDistr ∧ ‖w‖ ≤ C * ‖x‖ * ‖y‖)

end BilinearSeries

section L2

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

end L2

end BesovSpace

end TauCeti
