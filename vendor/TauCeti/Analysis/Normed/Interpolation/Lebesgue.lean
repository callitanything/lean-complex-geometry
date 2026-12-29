/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Interpolation/Lebesgue.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.MeasureTheory.Function.Lp.L1AddLinfty
import TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.Analysis.Convex.Continuous
import TauCeti.MeasureTheory.Function.Lp.One

/-!
# The Lebesgue couple `(L^{p₀}, L^{p₁})`

For `1 ≤ p₀, p₁ ≤ ∞` the Lebesgue spaces `L^{p₀}(μ; E)` and `L^{p₁}(μ; E)` form a compatible
couple, `TauCeti.CompatibleCouple.lebesgue`, inside the common ambient space `L¹ + L^∞`
(`TauCeti.L1AddLinfty`). This is the couple whose complex and real interpolation spaces are the
`Lᵖ` and Lorentz spaces (Bergh–Löfström, Chapter 5). Its intersection is `L^{p₀} ∩ L^{p₁}`, the
pairs of functions agreeing almost everywhere (`TauCeti.CompatibleCouple.mem_lebesgue_inter_iff`),
and its sum is `L^{p₀} + L^{p₁}`, in which two decompositions agree exactly when their sums agree
almost everywhere (`TauCeti.CompatibleCouple.lebesgue_fstToSum_add_sndToSum_eq_iff`), and a
decomposition is a function `g ∈ Lᵖ` exactly when its sum agrees with `g` almost everywhere
(`TauCeti.CompatibleCouple.lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff`). Maps
`L^{p₀} → L^{q₀}` and `L^{p₁} → L^{q₁}` that agree on functions agreeing almost everywhere agree on
the intersection, so form a map of Lebesgue couples
(`TauCeti.CompatibleCouple.lebesgue_fstToSum_eq_sndToSum`), and then `T₀ f₀ + T₁ f₁` depends
only on `f₀ + f₁` almost everywhere
(`TauCeti.CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add`). At the
exponents `1` and `∞` the couple has the same decompositions as `TauCeti.CompatibleCouple.l1Linfty`,
so the embedding of its sum space into `L¹ + L^∞` is a surjective isometry
(`TauCeti.CompatibleCouple.lebesgue_one_top_sumSpaceEmbed_surjective`,
`TauCeti.CompatibleCouple.norm_lebesgue_one_top_sumSpaceEmbed`).
Any almost everywhere splitting `f₀ + f₁` of a function representing an element `v` of the sum
bounds the `K`-functional: `K(t, v) ≤ ‖f₀‖_{p₀} + t ‖f₁‖_{p₁}` for `t > 0`
(`TauCeti.CompatibleCouple.ofReal_kFunctional_lebesgue_le_eLpNorm_add_mul`). For finite exponents
the couple is regular (`TauCeti.CompatibleCouple.isRegular_lebesgue`): the simple functions with
support of finite measure lie in the intersection and are dense in both endpoints.

For `p₀ ≤ p ≤ p₁` the space `Lᵖ` is an intermediate space of the couple: there are continuous
injections

`L^{p₀} ∩ L^{p₁} → Lᵖ → L^{p₀} + L^{p₁}`,

`TauCeti.CompatibleCouple.lebesgueInterToLp` and `TauCeti.CompatibleCouple.lpToLebesgueSum`, of
norm at most `1` and `2` respectively, compatible with the embeddings into `L¹ + L^∞`, reducing to
the canonical maps at the endpoints `p = p₀` and `p = p₁`, and composing to the canonical
inclusion of the intersection into the sum
(`TauCeti.CompatibleCouple.lpToLebesgueSum_lebesgueInterToLp`). The norm bounds are
`‖f‖_p ≤ max (‖f‖_{p₀}, ‖f‖_{p₁})` (`MeasureTheory.eLpNorm_le_max_of_le_of_le`) and the
decomposition `Lᵖ ⊆ L^{p₀} + L^{p₁}` with both parts of norm at most `‖f‖_p`
(`MeasureTheory.Lp.exists_add_ae_eq_of_le_of_le`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §2.3 and §5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable (𝕜 E : Type*) {α : Type*} {mα : MeasurableSpace α} (μ : Measure α) [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The Lebesgue couple `(L^{p₀}, L^{p₁})` for `1 ≤ p₀, p₁ ≤ ∞`, with both spaces embedded in the
common ambient space `L¹ + L^∞` by `TauCeti.L1AddLinfty.ofLp`. -/
def lebesgue : CompatibleCouple 𝕜 (Lp E p₀ μ) (Lp E p₁ μ) (L1AddLinfty 𝕜 E μ) where
  embed₀ := L1AddLinfty.ofLp
  embed₁ := L1AddLinfty.ofLp
  embed₀_injective := L1AddLinfty.ofLp_injective
  embed₁_injective := L1AddLinfty.ofLp_injective

variable {𝕜 E μ p₀ p₁}

@[simp]
theorem lebesgue_embed₀ : (lebesgue 𝕜 E μ p₀ p₁).embed₀ = L1AddLinfty.ofLp :=
  (rfl)

@[simp]
theorem lebesgue_embed₁ : (lebesgue 𝕜 E μ p₀ p₁).embed₁ = L1AddLinfty.ofLp :=
  (rfl)

/-- The intersection of the Lebesgue couple consists of the pairs of functions that agree almost
everywhere: it is `L^{p₀} ∩ L^{p₁}`. -/
theorem mem_lebesgue_inter_iff {x : Lp E p₀ μ × Lp E p₁ μ} :
    x ∈ (lebesgue 𝕜 E μ p₀ p₁).inter ↔ ⇑x.1 =ᵐ[μ] ⇑x.2 := by
  rw [mem_inter_iff, lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.ofLp_eq_ofLp_iff]

/-- A decomposition `f₀ + f₁` in `L^{p₀} + L^{p₁}` is the function `g ∈ Lᵖ` of `L¹ + L^∞` exactly
when `f₀ + f₁ = g` almost everywhere. -/
theorem lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f₀ : Lp E p₀ μ} {f₁ : Lp E p₁ μ} {g : Lp E p μ} :
    (lebesgue 𝕜 E μ p₀ p₁).sumSpaceEmbed
        ((lebesgue 𝕜 E μ p₀ p₁).fstToSum f₀ + (lebesgue 𝕜 E μ p₀ p₁).sndToSum f₁) =
      L1AddLinfty.ofLp g ↔ ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑g := by
  simp only [← (l1Linfty 𝕜 E μ).sumSpaceEmbed_injective.eq_iff, map_add, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.sumSpaceEmbed_ofLp]
  exact L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_iff 𝕜

section Regular

end Regular

section Intermediate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Intermediate

end TauCeti.CompatibleCouple
