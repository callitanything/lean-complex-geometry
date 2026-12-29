/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Frechet.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# The Fréchet space of functions supported in a fixed compact set

For a compact set `K` in a real normed space `E` and a real Banach space `F`, the space
`𝓓^{n}_{K}(E, F)` of `C^n` functions `E → F` supported in `K` is a Fréchet space: its topology is
given by the countably many seminorms `N_i` (the sup norms of the iterated derivatives of order
`i ≤ n`), and it is complete (`ContDiffMapSupportedIn.instCompleteSpace`). Completeness is the
classical fact that `C^n` functions whose derivatives of every order `i ≤ n` converge uniformly
have a `C^n` limit, whose derivatives are the limits of the derivatives
(`HasFTaylorSeriesUpTo.of_tendstoLocallyUniformly`); the support condition passes to the limit
pointwise.

Being completely metrizable, `𝓓^{n}_{K}(E, F)` is a Baire space and hence barrelled
(`BaireSpace.instBarrelledSpace`), so the Banach–Steinhaus theorem applies to it. The main
consequence proved here is that a bilinear map on `𝓓^{n₁}_{K₁}(E₁, F₁) × 𝓓^{n₂}_{K₂}(E₂, F₂)`
with values in a normed space that is continuous in each variable separately is bounded by a
product of the seminorms `N_{≤k}` of a single finite order `k`
(`LinearMap.exists_bound_supportedIn_of_continuous`). Such a bilinear map arises from every
continuous linear map from test functions to distributions, by pairing; the bound is the
continuity hypothesis of the Schwartz kernel theorem for test functions supported in small compact
sets, `LinearMap.exists_schwartzKernel_supportedIn`. Conversely, a bilinear map on test functions on
open sets satisfying such a bound on each pair of compact sets is continuous in each variable
(`LinearMap.continuous_apply_left_of_bound`, `LinearMap.continuous_apply_right_of_bound`).

## Main results

* `ContDiffMapSupportedIn.instCompleteSpace`: `𝓓^{n}_{K}(E, F)` is complete when `F` is.
* `ContDiffMapSupportedIn.instBaireSpace`: with the countably generated uniformity
  (`ContDiffMapSupportedIn.instIsCountablyGeneratedUniformity`), completeness makes
  `𝓓^{n}_{K}(E, F)` completely metrizable, hence a Baire space and barrelled.
* `ContDiffMapSupportedIn.supSeminorm_apply_eq_of_scalars`: the seminorms `N_{≤i}` do not depend
  on the field of scalars.
* `ContDiffMapSupportedIn.supSeminorm_mono`: the seminorms `N_{≤i}` increase with `i`.
* `ContDiffMapSupportedIn.supSeminorm_eq_zero_iff`: each seminorm `N_{≤i}` vanishes only at zero.
* `ContDiffMapSupportedIn.withSeminorms_supSeminorm_self`: for finite `ℓ`, the single seminorm
  `max_{j ≤ ℓ} N_j` defines the topology of `𝓓^{ℓ}_{K}(E, F)`.
* `LinearMap.exists_bound_supportedIn_of_continuous`: a separately continuous bilinear map on two
  such spaces is bounded by `C N_{≤k}(φ) N_{≤k}(ψ)` for some `C` and `k`.
* `LinearMap.exists_bound_ofSupportedIn_of_continuous`: the same bound on each pair of compact
  sets for a separately continuous bilinear map on test functions on open sets.
* `LinearMap.continuous_apply_left_of_bound`, `LinearMap.continuous_apply_right_of_bound`:
  conversely, a bilinear map on test functions on open sets with such a bound on each pair of
  compact sets is continuous in each variable.
* `ContDiffMapSupportedIn.supSeminorm_le_of_forall_norm_iteratedFDeriv_le`: a uniform bound `B`
  on the derivatives of order at most `r` bounds the seminorm `N_{≤r}` by `B`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.1 and the proof of Theorem 5.2.1.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 13 (the spaces
  `C^m_c(K)` are Fréchet spaces) and Theorem 34.1.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology Uniformity ContDiff BoundedContinuousFunction Distributions

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {K : Compacts E}

/-- The topology of `𝓓^{n}_{K}(E, F)` is given by countably many seminorms, so it is first
countable. -/
instance instFirstCountableTopology : FirstCountableTopology 𝓓^{n}_{K}(E, F) :=
  (ContDiffMapSupportedIn.withSeminorms ℝ E F n K).firstCountableTopology

/-- The uniformity of `𝓓^{n}_{K}(E, F)` is countably generated, so with completeness the space is
completely metrizable. -/
instance instIsCountablyGeneratedUniformity : (𝓤 𝓓^{n}_{K}(E, F)).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

/-- The space `𝓓^{n}_{K}(E, F)` of `C^n` functions supported in `K` is complete when `F` is. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace 𝓓^{n}_{K}(E, F) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  -- The images of `l` under the structure maps converge uniformly to some `g i`.
  let ι := ContinuousLinearMap.pi (structureMapCLM ℝ n (E := E) (F := F) (K := K))
  obtain ⟨g, hg⟩ :=
    CompleteSpace.complete (hl.map (isUniformEmbedding_pi_structureMapCLM ℝ).uniformContinuous)
  have hunif (i : ℕ) :
      TendstoUniformly (fun (f : 𝓓^{n}_{K}(E, F)) ↦ ⇑(structureMapCLM ℝ n i f)) (g i) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg i)
  -- Up to the order `n` these are uniform limits of iterated derivatives.
  have hderiv (i : ℕ) (hi : (i : WithTop ℕ∞) ≤ n) :
      TendstoUniformly (fun (f : 𝓓^{n}_{K}(E, F)) ↦ iteratedFDeriv ℝ i f) (g i) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      simp [structureMapCLM_apply, show (i : ℕ∞) ≤ n by exact_mod_cast hi])).1 (hunif i)
  -- Above the order `n` the structure maps vanish, so the limits do too.
  have hzero {i : ℕ} (hi : ¬(i : ℕ∞) ≤ n) (x : E) : g i x = 0 :=
    tendsto_nhds_unique ((hunif i).tendsto_at x) (tendsto_const_nhds.congr fun f ↦ by
      simp [structureMapCLM_apply, hi])
  -- The limit function `h` vanishes outside `K` and has the Taylor series `g`.
  let h : E → F := fun x ↦ (g 0 x).curry0
  have hlim (x : E) : Tendsto (fun f : 𝓓^{n}_{K}(E, F) ↦ f x) l (𝓝 (h x)) := by
    simpa [Function.comp_def, h] using ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto
      _).comp ((hderiv 0 (by simp)).tendsto_at x)
  -- The coefficients of `ftaylorSeries ℝ f` are by definition the iterated derivatives of `f`.
  have hp : HasFTaylorSeriesUpTo n h fun x i ↦ g i x :=
    .of_tendstoLocallyUniformly (fun f ↦ f.contDiff.ftaylorSeries)
      (fun m hm ↦ (hderiv m hm).tendstoLocallyUniformly) hlim
  have hsupp : support h ⊆ K := fun x hx ↦ by_contra fun hxK ↦ hx <|
    tendsto_nhds_unique (hlim x) (tendsto_const_nhds.congr fun f ↦ (f.zero_on_compl hxK).symm)
  let f₀ : 𝓓^{n}_{K}(E, F) := .of_support_subset hp.contDiff hsupp
  -- Convergence to `f₀` is convergence of every structure map.
  have hf₀ : ι f₀ = g := by
    funext i
    ext x : 1
    by_cases hi : (i : ℕ∞) ≤ n
    · simp only [ι, ContinuousLinearMap.pi_apply, structureMapCLM_apply, hi, ite_true]
      exact (hp.eq_iteratedFDeriv (by exact_mod_cast hi) x).symm
    · simp [ι, structureMapCLM_apply, hi, hzero hi x]
  exact ⟨f₀, (isUniformEmbedding_pi_structureMapCLM ℝ).isInducing.tendsto_nhds_iff.2
    (hf₀ ▸ hg)⟩

/-- As a complete metrizable space, `𝓓^{n}_{K}(E, F)` is a Baire space; in particular it is
barrelled (`BaireSpace.instBarrelledSpace`), so the Banach–Steinhaus theorem applies to it. -/
instance instBaireSpace [CompleteSpace F] : BaireSpace 𝓓^{n}_{K}(E, F) :=
  BaireSpace.of_completelyPseudoMetrizable

section Scalars

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

end Scalars

end ContDiffMapSupportedIn

/-! ### Finite order -/

namespace ContDiffMapSupportedIn

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  {ℓ : ℕ} {K : Compacts E}

end ContDiffMapSupportedIn

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {K : Compacts E}

/-- A function supported in `K` whose derivatives of order at most `r` are bounded by `B`
has `sup_{i ≤ r} N_i χ ≤ B`. -/
theorem supSeminorm_le_of_forall_norm_iteratedFDeriv_le {χ : 𝓓_{K}(E, F)} {r : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ≤ r, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) :
    ContDiffMapSupportedIn.supSeminorm ℂ E F ⊤ K r χ ≤ B :=
  Seminorm.finset_sup_apply_le hB fun i hi ↦
    (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hB i χ).2 fun x _ ↦ h i (Finset.mem_Iic.1 hi) x

end ContDiffMapSupportedIn

namespace LinearMap

variable {𝕜 E₁ F₁ E₂ F₂ G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedSpace 𝕜 F₁] [SMulCommClass ℝ 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedSpace 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n₁ n₂ : ℕ∞} {K₁ : Compacts E₁} {K₂ : Compacts E₂}

end LinearMap

namespace LinearMap

open TestFunction

variable {𝕜 E D F₁ F₂ G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace 𝕜 F₁] [IsScalarTower ℝ 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace 𝕜 F₂] [IsScalarTower ℝ 𝕜 F₂]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]
  {n₁ n₂ : ℕ∞} {Ω : Opens E} {O : Opens D}

end LinearMap
