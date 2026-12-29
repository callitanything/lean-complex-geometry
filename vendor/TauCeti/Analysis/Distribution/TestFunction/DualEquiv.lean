/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/DualEquiv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Maps on vector-valued tests as operator-valued distributions

Let `F` be a finite-dimensional real normed space, `V` a real normed space and `Ω` an open subset
of a real normed space `E`. A continuous linear map `T` from the `F`-valued test functions
`𝓓^{n}(Ω, F)` to `V` determines the `F →L[ℝ] V`-valued distribution

`ψ ↦ (v ↦ T (ψ • v))`

on the real test functions `𝓓^{n}(Ω, ℝ)`. Conversely, writing an `F`-valued test function
componentwise in a basis `(bᵢ)` of `F`, as `φ = ∑ᵢ (bᵢ* ∘ φ) • bᵢ`, an `F →L[ℝ] V`-valued
distribution `S` determines the map `φ ↦ ∑ᵢ S (bᵢ* ∘ φ) bᵢ`, independently of the basis. These two
constructions are mutually inverse, and both are continuous for the topologies of uniform
convergence on compact sets of tests (`TestFunction.dualEquivDistribution`).

For `V = ℝ`, this identifies functionals on vector-valued tests, such as currents in a Euclidean
chart (where the tests are the differential forms, valued in alternating maps), with Mathlib's
dual-valued distributions `𝓓'^{n}(Ω, F →L[ℝ] ℝ)`. Statements about distributions, for instance a
constancy criterion for distributions all of whose derivatives vanish, thereby transfer
componentwise to functionals on vector-valued tests. The equivalence intertwines the derivatives on
both sides (`TestFunction.dualEquivDistribution_lineDeriv`) and sends integration against a locally
integrable field `G : E → F →L[ℝ] V` to the distribution of `G`
(`TestFunction.dualEquivDistribution_integralAgainstBilinCLM`).

## Main declarations

* `TestFunction.dualEquivDistribution`: the continuous linear equivalence between
  `𝓓^{n}(Ω, F) →L_c[ℝ] V` and `𝓓'^{n}(Ω, F →L[ℝ] V)`.
* `TestFunction.dualEquivDistribution_apply_apply` and
  `TestFunction.dualEquivDistribution_symm_apply_eq_sum`: its formula, and the formula of its
  inverse in an arbitrary basis of `F`.
* `TestFunction.dualEquivDistribution_lineDeriv`: compatibility with directional derivatives, and
  `TestFunction.lineDeriv_dualEquivDistribution_eq_zero`: a functional annihilating all
  derivatives `∂_v φ` gives a distribution with vanishing derivative along `v`.
* `TestFunction.dualEquivDistribution_integralAgainstBilinCLM` and
  `TestFunction.dualEquivDistribution_symm_ofFun`: compatibility with integration against a
  locally integrable function.

## References

* L. Schwartz, *Théorie des distributions à valeurs vectorielles I*, Ann. Inst. Fourier 7 (1957).
-/

public section

noncomputable section

namespace TestFunction

open TopologicalSpace ContinuousLinearMap MeasureTheory
open scoped Distributions CompactConvergenceCLM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞}

/-- The continuous linear map underlying `dualEquivDistribution`, written in the basis
`Module.finBasis ℝ F` so that each summand is visibly continuous. -/
private def toDistributionCLM :
    (𝓓^{n}(Ω, F) →L_c[ℝ] V) →L[ℝ] 𝓓'^{n}(Ω, F →L[ℝ] V) :=
  ∑ i, Distribution.mapCLM
      (StrongDual.smulRightL ℝ F V ((Module.finBasis ℝ F).coord i).toContinuousLinearMap)
    ∘L (postcompCLM (toSpanSingleton ℝ (Module.finBasis ℝ F i))).precompCompactConvergenceCLM V

private theorem toDistributionCLM_apply_apply (T : 𝓓^{n}(Ω, F) →L_c[ℝ] V)
    (ψ : 𝓓^{n}(Ω, ℝ)) (v : F) :
    toDistributionCLM T ψ v = T (postcompCLM (toSpanSingleton ℝ v) ψ) := by
  -- Expand `ψ • v` in the basis inside `T`, and use linearity of `T`.
  conv_rhs => rw [← sum_postcompCLM_toSpanSingleton_coord (Module.finBasis ℝ F)
    (postcompCLM (toSpanSingleton ℝ v) ψ)]
  simp only [postcompCLM_postcompCLM_toSpanSingleton, map_smul, map_sum, toDistributionCLM,
    sum_apply, coe_comp, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Distribution.mapCLM_apply, smulRightL_apply_apply, smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  -- The `simps` lemma of `precompCompactConvergenceCLM` returns a plain continuous linear map, so
  -- evaluating it through the `→L_c` type synonym is a definitional unfolding.
  rfl

/-- The continuous linear map underlying the inverse of `dualEquivDistribution`, written in the
basis `Module.finBasis ℝ F`. -/
private def ofDistributionCLM :
    𝓓'^{n}(Ω, F →L[ℝ] V) →L[ℝ] (𝓓^{n}(Ω, F) →L_c[ℝ] V) :=
  ∑ i, (postcompCLM ((Module.finBasis ℝ F).coord i).toContinuousLinearMap
      ).precompCompactConvergenceCLM V ∘L
    Distribution.mapCLM (apply ℝ V (Module.finBasis ℝ F i))

private theorem ofDistributionCLM_apply (S : 𝓓'^{n}(Ω, F →L[ℝ] V)) (φ : 𝓓^{n}(Ω, F)) :
    ofDistributionCLM S φ = ∑ i,
      S (postcompCLM ((Module.finBasis ℝ F).coord i).toContinuousLinearMap φ)
        (Module.finBasis ℝ F i) := by
  simp only [ofDistributionCLM, sum_apply, coe_comp, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Evaluation of `precompCompactConvergenceCLM` through the `→L_c` type synonym, as in
  -- `toDistributionCLM_apply_apply`.
  change Distribution.mapCLM (apply ℝ V (Module.finBasis ℝ F i)) S
    (postcompCLM ((Module.finBasis ℝ F).coord i).toContinuousLinearMap φ) = _
  rw [Distribution.mapCLM_apply, apply_apply]

private theorem ofDistributionCLM_toDistributionCLM (T : 𝓓^{n}(Ω, F) →L_c[ℝ] V) :
    ofDistributionCLM (toDistributionCLM T) = T := by
  ext φ
  rw [ofDistributionCLM_apply]
  simp_rw [toDistributionCLM_apply_apply]
  rw [← map_sum, sum_postcompCLM_toSpanSingleton_coord]

private theorem toDistributionCLM_ofDistributionCLM (S : 𝓓'^{n}(Ω, F →L[ℝ] V)) :
    toDistributionCLM (ofDistributionCLM S) = S := by
  ext ψ v
  rw [toDistributionCLM_apply_apply, ofDistributionCLM_apply]
  conv_rhs => rw [← (Module.finBasis ℝ F).sum_repr v, map_sum]
  simp [postcompCLM_postcompCLM_toSpanSingleton]

/-- **Maps on vector-valued tests are operator-valued distributions.** For a finite-dimensional
real normed space `F` and a real normed space `V`, the continuous linear maps from the `F`-valued
test functions on `Ω` to `V` correspond to the `F →L[ℝ] V`-valued distributions on `Ω`: a map `T`
corresponds to the distribution `ψ ↦ (v ↦ T (ψ • v))`. Both spaces carry the topology of uniform
convergence on compact sets, and the correspondence is a homeomorphism for these topologies. -/
def dualEquivDistribution : (𝓓^{n}(Ω, F) →L_c[ℝ] V) ≃L[ℝ] 𝓓'^{n}(Ω, F →L[ℝ] V) :=
  ContinuousLinearEquiv.ofContinuousLinearMap toDistributionCLM ofDistributionCLM
    (ContinuousLinearMap.ext toDistributionCLM_ofDistributionCLM)
    (ContinuousLinearMap.ext ofDistributionCLM_toDistributionCLM)

/-- The distribution attached to a continuous linear map `T` on `F`-valued tests evaluates a real
test function `ψ` at `v : F` as `T (ψ • v)`. -/
@[simp]
theorem dualEquivDistribution_apply_apply (T : 𝓓^{n}(Ω, F) →L_c[ℝ] V) (ψ : 𝓓^{n}(Ω, ℝ)) (v : F) :
    dualEquivDistribution T ψ v = T (postcompCLM (toSpanSingleton ℝ v) ψ) :=
  toDistributionCLM_apply_apply T ψ v

variable [MeasurableSpace E] [OpensMeasurableSpace E]

end TestFunction
