/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/Regularization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Regularization of distributions

For a distribution `T` on an open set `Ω` and a test function `ρ`, the **regularization**
`T.translatePairing ρ` is the function `x ↦ T (ρ (· - x))`, defined at every `x` for which the
translate `ρ (· - x)` is supported in `Ω`; it is the convolution of `T` with the reflection
`ρ (- ·)` of `ρ`. This file shows that it is smooth on the open set of such `x`, with derivatives
given by the distributional derivatives of `T`:

`∂_v (x ↦ T (ρ (· - x))) = x ↦ (∂_v T) (ρ (· - x))`.

Consequently, if every distributional derivative of `T` vanishes, the regularization is constant
on each preconnected open set of admissible translations. This is the regularization step in the
classical proof that a distribution whose derivatives all vanish on a connected open set is a
constant multiple of Lebesgue measure. The admissible translations form an open set by
`IsCompact.isOpen_setOf_mapsTo_add`, since `ρ` has compact support.

Integrating the regularization against an integrable compactly supported function `f` gives `T`
applied to the convolution `f ⋆ ρ`, so regularizations recover `T` as the kernel `ρ` shrinks. This
commutes `T` with an integral of test functions. On tests supported in a fixed compact set, `T` is
bounded by finitely many derivatives, hence by the sup norm of a jet with values in a Banach space;
by Hahn–Banach each scalar functional of `T` extends continuously to that space, where it commutes
with the Bochner integral. The same argument passes `T` under any integral `∫ f y dμ` of test
functions over a compact parameter space, supported in a common compact set and with jointly
continuous derivatives, such as the Fourier integral `φ ∫ ψ η e_η dη` of modulated cutoffs.

Differentiability rests on the finite order of a distribution on each compact set,
`Distribution.exists_norm_apply_le` from `TauCeti.Analysis.Distribution.Order`: the first-order
Taylor remainder of `x ↦ ρ (· - x)` is supported in a fixed compact set and all of its
derivatives are `o(‖h‖)` uniformly, so its image under `T` is `o(‖h‖)` as well.

## Main declarations

* `Distribution.translatePairing`: the regularization `x ↦ T (ρ (· - x))`.
* `Distribution.fderiv_translatePairing_apply`: the derivative identity.
* `Distribution.contDiffOn_translatePairing`: the regularization is smooth.
* `Distribution.translatePairing_eq_of_lineDerivOp_eq_zero`: if all derivatives of `T` vanish,
  the regularization is constant on preconnected open sets of admissible translations.
* `Distribution.apply_eq_integral_smul_translatePairing`: pairing the regularization with an
  integrable compactly supported `f` is `T` applied to the convolution `f ⋆ ρ`,
  `T (f ⋆ ρ) = ∫ f y • T (ρ (· - y)) dy`.
* `Distribution.apply_eq_integral_of_continuous_iteratedFDeriv`: `T (∫ f y dμ) = ∫ T (f y) dμ` for
  a compact-parameter family of test functions with jointly continuous derivatives, and its
  complex form `Distribution.complexPairing_eq_integral_of_continuous_iteratedFDeriv`.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I*][hormander2003],
  §2.1 for the local order estimate and Theorem 4.1.1 for the smoothness of regularizations and
  their derivatives.
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace TestFunction LineDeriv Metric
open scoped Distributions ContDiff

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω V : Opens E}

variable [FiniteDimensional ℝ E]

section Convolution

open MeasureTheory Function
open ContinuousLinearMap (lsmul)
open scoped Convolution BoundedContinuousFunction Pointwise NNReal

variable (E) in
/-- Indices `(i, j)` of the values of an `i`-th derivative, `i ≤ N`, on the tuple of vectors of
`Module.finBasis ℝ E` indexed by `j`. -/
private abbrev JetIndex (N : ℕ) := Σ i : Fin (N + 1), Fin i → Fin (Module.finrank ℝ E)

/-- The values of a family of multilinear maps of orders at most `N` on tuples of basis
vectors. -/
private noncomputable def basisEvalCLM (N : ℕ) :
    (Π i : Fin (N + 1), E [×i]→L[ℝ] ℝ) →L[ℝ] JetIndex E N → ℝ :=
  ContinuousLinearMap.pi fun k =>
    ContinuousMultilinearMap.apply ℝ _ ℝ (fun l => Module.finBasis ℝ E (k.2 l)) ∘L
      ContinuousLinearMap.proj k.1

/-- A multilinear map is determined by its values on tuples of basis vectors. -/
private theorem basisEvalCLM_injective (N : ℕ) : Injective (basisEvalCLM (E := E) N) :=
  fun _ _ h => funext fun i => ContinuousMultilinearMap.toMultilinearMap_injective <|
    Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ E) fun v => congrFun h ⟨i, v⟩

/-- On these finite-dimensional families, the norm is controlled by the values on tuples of basis
vectors. -/
private theorem exists_norm_le_mul_norm_basisEvalCLM (N : ℕ) :
    ∃ C : ℝ≥0, ∀ A : Π i : Fin (N + 1), E [×i]→L[ℝ] ℝ, ‖A‖ ≤ C * ‖basisEvalCLM N A‖ := by
  obtain ⟨C, -, hC⟩ := (basisEvalCLM (E := E) N).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (basisEvalCLM_injective N))
  exact ⟨C, ZeroHomClass.bound_of_antilipschitz _ hC⟩

/-- The values on tuples of basis vectors of the derivatives of order at most `N` of a smooth
function supported in `K`, as one bounded continuous real-valued jet. -/
private noncomputable def basisJetCLM (K : Compacts E) (N : ℕ) :
    𝓓_{K}(E, ℝ) →L[ℝ] E →ᵇ (JetIndex E N → ℝ) :=
  (basisEvalCLM N).compLeftContinuousBounded E ∘L
    ∑ i, (ContinuousLinearMap.single ℝ (fun i : Fin (N + 1) => E [×i]→L[ℝ] ℝ) i
      ).compLeftContinuousBounded E ∘L ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i

private theorem basisJetCLM_apply (K : Compacts E) (N : ℕ) (χ : 𝓓_{K}(E, ℝ)) (x : E) :
    basisJetCLM K N χ x = basisEvalCLM N fun i => iteratedFDeriv ℝ i χ x := by
  simp only [basisJetCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply]
  congr 1
  ext1 i
  simp

private theorem basisJetCLM_apply_apply (K : Compacts E) (N : ℕ) (χ : 𝓓_{K}(E, ℝ)) (x : E)
    (k : JetIndex E N) :
    basisJetCLM K N χ x k = iteratedFDeriv ℝ k.1 χ x (fun l => Module.finBasis ℝ E (k.2 l)) := by
  rw [basisJetCLM_apply]
  rfl

/-- The derivatives of order at most `N` of a smooth function supported in `K` are bounded by the
norm of its jet. -/
private theorem exists_norm_iteratedFDeriv_le_mul_norm_basisJetCLM (K : Compacts E) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (χ : 𝓓_{K}(E, ℝ)), ∀ i ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ i χ x‖ ≤ C * ‖basisJetCLM K N χ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_basisEvalCLM (E := E) N
  refine ⟨C, fun χ i hi x => ?_⟩
  calc ‖iteratedFDeriv ℝ i χ x‖
      ≤ ‖fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x‖ :=
        norm_le_pi_norm (fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x) ⟨i, Nat.lt_succ_of_le hi⟩
    _ ≤ C * ‖basisJetCLM K N χ x‖ := by rw [basisJetCLM_apply]; exact hC _
    _ ≤ C * ‖basisJetCLM K N χ‖ := by gcongr; exact (basisJetCLM K N χ).norm_coe_le_norm x

/-- On tests supported in a compact `K ⊆ Ω`, a distribution is bounded by a constant multiple of
the norm of a jet of finite order. -/
private theorem exists_norm_apply_le_mul_norm_basisJetCLM (T : 𝓓'(Ω, F)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ χ : 𝓓_{K}(E, ℝ), ‖T (ofSupportedInCLM ℝ hKΩ χ)‖ ≤ C * ‖basisJetCLM K N χ‖ := by
  obtain ⟨N, C, -, hC0, hC⟩ := T.exists_norm_apply_le hKΩ
  obtain ⟨C₀, hC₀⟩ := exists_norm_iteratedFDeriv_le_mul_norm_basisJetCLM K N
  refine ⟨N, C * C₀, by positivity, fun χ => ?_⟩
  rw [mul_assoc]
  exact hC _ (by simpa using χ.tsupport_subset) _ (by positivity) fun i hi x => by
    simpa using hC₀ χ i hi x

/-- A scalar functional of a distribution, restricted to tests supported in `K` and bounded by
the norm of their jets, is the composition of the jet with a continuous functional on the space of
jets (Hahn–Banach). -/
private theorem exists_continuousLinearMap_comp_basisJetCLM_eq (T : 𝓓'(Ω, F)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ χ : 𝓓_{K}(E, ℝ), ‖T (ofSupportedInCLM ℝ hKΩ χ)‖ ≤ C * ‖basisJetCLM K N χ‖)
    (ℓ : F →L[ℝ] ℝ) :
    ∃ g : (E →ᵇ (JetIndex E N → ℝ)) →L[ℝ] ℝ,
      ∀ χ : 𝓓_{K}(E, ℝ), g (basisJetCLM K N χ) = ℓ (T (ofSupportedInCLM ℝ hKΩ χ)) := by
  have hinj : Injective (basisJetCLM K N) := fun χ χ' h => by
    refine ContDiffMapSupportedIn.structureMapCLM_zero_injective ℝ (n := ⊤) ?_
    ext1 x
    have hx : (fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ x) =
        fun i : Fin (N + 1) => iteratedFDeriv ℝ i χ' x :=
      basisEvalCLM_injective N (by rw [← basisJetCLM_apply K N χ x, ← basisJetCLM_apply, h])
    simpa [ContDiffMapSupportedIn.structureMapCLM_top_apply] using congrFun hx ⟨0, N.succ_pos⟩
  let e := LinearEquiv.ofInjective (basisJetCLM K N).toLinearMap hinj
  let g₁ : LinearMap.range (basisJetCLM K N).toLinearMap →ₗ[ℝ] ℝ :=
    (ℓ ∘L (T : 𝓓(Ω, ℝ) →L[ℝ] F) ∘L ofSupportedInCLM ℝ hKΩ).toLinearMap ∘ₗ e.symm.toLinearMap
  -- `g₁` is by definition `ℓ ∘ T` read through the inverse of `e`.
  have hg₁ (χ : 𝓓_{K}(E, ℝ)) : g₁ (e χ) = ℓ (T (ofSupportedInCLM ℝ hKΩ χ)) :=
    congrArg (fun χ => ℓ (T (ofSupportedInCLM ℝ hKΩ χ))) (e.symm_apply_apply χ)
  have hc : 0 ≤ ‖ℓ‖ * C := by positivity
  obtain ⟨g, hg, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ g₁
    (p := (‖ℓ‖ * C).toNNReal • normSeminorm ℝ _)
    (continuous_norm.const_smul _) fun w => by
      obtain ⟨χ, rfl⟩ := e.surjective w
      rw [hg₁, smul_apply, coe_normSeminorm, LinearEquiv.ofInjective_apply, NNReal.smul_def,
        Real.coe_toNNReal _ hc, smul_eq_mul, mul_assoc]
      exact (ℓ.le_opNorm _).trans (by gcongr; exact hbound χ)
  exact ⟨g, fun χ => by
    rw [← hg₁, ← hg, LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe]⟩

variable [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
  [μ.IsAddLeftInvariant]

end Convolution

section ParametricIntegral

open MeasureTheory Function
open scoped BoundedContinuousFunction

variable [CompleteSpace F] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- A family of smooth functions supported in `K` with jointly continuous derivatives has an
integrable path of jets, which integrates to the jet of the integral of the family. -/
private theorem integral_basisJetCLM_eq {K : Compacts E} (N : ℕ) {f : Y → 𝓓_{K}(E, ℝ)}
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓_{K}(E, ℝ)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    Integrable (fun y ↦ basisJetCLM K N (f y)) μ ∧
      ∫ y, basisJetCLM K N (f y) ∂μ = basisJetCLM K N ψ := by
  have hfc : Continuous f :=
    ContDiffMapSupportedIn.continuous_of_continuous_iteratedFDeriv fun k _ ↦ hf k
  have hΘi : Integrable (fun y ↦ basisJetCLM K N (f y)) μ :=
    ((basisJetCLM K N).continuous.comp hfc).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hΘi, ?_⟩
  -- The jets of `ψ` are the integrals of the jets of the `f y`.
  have hderiv (k : ℕ) (x : E) :
      iteratedFDeriv ℝ k ψ x = ∫ y, iteratedFDeriv ℝ k (f y) x ∂μ := by
    rw [show (ψ : E → ℝ) = fun z ↦ ∫ y, f y z ∂μ from funext hψ]
    exact TauCeti.iteratedFDeriv_integral_of_continuous_jets isOpen_univ
      (fun y ↦ (f y).contDiff.contDiffOn) (fun k ↦ (hf k).continuousOn) k (mem_univ x)
  ext x k : 2
  have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k).comp
    (BoundedContinuousFunction.evalCLM ℝ x)).integral_comp_comm hΘi
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    BoundedContinuousFunction.evalCLM_apply] at hL
  have hki : Integrable (fun y ↦ iteratedFDeriv ℝ k.1 (f y) x) μ :=
    ((hf k.1).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← hL, basisJetCLM_apply_apply, hderiv, ContinuousMultilinearMap.integral_apply hki]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [basisJetCLM_apply_apply])

/-- **A distribution passes under a compact-parameter integral.** Let `f y`, for `y` in a compact
space `Y`, be test functions supported in a fixed compact `K ⊆ Ω` whose derivatives of every
order are jointly continuous in `y` and the point. If the test function `ψ` is the integral
`ψ x = ∫ f y x ∂μ` against a finite measure `μ`, then

`T ψ = ∫ T (f y) ∂μ`. -/
theorem apply_eq_integral_of_continuous_iteratedFDeriv (T : 𝓓'(Ω, F)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {f : Y → 𝓓(Ω, ℝ)} (hfK : ∀ y, tsupport (f y) ⊆ K)
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    T ψ = ∫ y, T (f y) ∂μ := by
  classical
  -- As in `apply_eq_integral_smul_translatePairing`: the jets of the `f y` form a path in a
  -- Banach space of jets, integrating to the jet of `ψ`, and Hahn–Banach extends each scalar
  -- functional of `T` to that space.
  obtain ⟨N, C, hC0, hbound⟩ := exists_norm_apply_le_mul_norm_basisJetCLM T hKΩ
  have hsK (y : Y) : support (f y) ⊆ K := (subset_tsupport _).trans (hfK y)
  let fK : Y → 𝓓_{K}(E, ℝ) := fun y ↦ .of_support_subset (f y).contDiff (hsK y)
  have hfK' (y : Y) : ⇑(fK y) = f y := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hfKΩ (y : Y) : ofSupportedInCLM ℝ hKΩ (fK y) = f y := by
    ext x
    simp [hfK']
  -- The test function `ψ` is supported in `K`.
  have hψK : support ψ ⊆ K := fun x hx ↦ by
    by_contra hxK
    refine hx ?_
    rw [hψ]
    exact integral_eq_zero_of_ae (ae_of_all _ fun y ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hfK y h))
  let ψK : 𝓓_{K}(E, ℝ) := .of_support_subset ψ.contDiff hψK
  have hψK' : ⇑ψK = ψ := funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hψψK : ofSupportedInCLM ℝ hKΩ ψK = ψ := by
    ext x
    simp [hψK']
  obtain ⟨hΘi, hint⟩ := integral_basisJetCLM_eq (μ := μ) N (f := fK)
    (fun k ↦ by simpa only [hfK'] using hf k) (ψ := ψK) fun x ↦ by simp [hψK', hfK', hψ]
  have hTi : Integrable (fun y ↦ T (f y)) μ :=
    (T.continuous.comp (TestFunction.continuous_of_continuous_iteratedFDeriv K.isCompact hKΩ hfK
      fun k _ ↦ hf k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- Scalarize, and extend the bounded functional `T` from the jets of tests by Hahn–Banach.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  rw [← ContinuousLinearMap.integral_comp_comm ℓ hTi]
  obtain ⟨g, hgjet⟩ := exists_continuousLinearMap_comp_basisJetCLM_eq T hKΩ hC0 hbound ℓ
  calc ℓ (T ψ) = g (∫ y, basisJetCLM K N (fK y) ∂μ) := by rw [hint, hgjet, hψψK]
    _ = ∫ y, ℓ (T (f y)) ∂μ := by
      rw [← g.integral_comp_comm hΘi]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [hgjet, hfKΩ])

/-- **The complex-linear extension passes under a compact-parameter integral.** Let `f y`, for `y`
in a compact space `Y`, be complex test functions supported in a fixed compact `K ⊆ Ω` whose
derivatives of every order are jointly continuous in `y` and the point. If the test function `ψ`
is the integral `ψ x = ∫ f y x ∂μ` against a finite measure `μ`, then

`T ψ = ∫ T (f y) ∂μ`. -/
theorem complexPairing_eq_integral_of_continuous_iteratedFDeriv (T : 𝓓'(Ω, ℂ))
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) {f : Y → 𝓓(Ω, ℂ)} (hfK : ∀ y, tsupport (f y) ⊆ K)
    (hf : ∀ k : ℕ, Continuous fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    {ψ : 𝓓(Ω, ℂ)} (hψ : ∀ x, ψ x = ∫ y, f y x ∂μ) :
    T.complexPairing ψ = ∫ y, T.complexPairing (f y) ∂μ := by
  -- The real and imaginary parts of the `f y` satisfy the same hypotheses.
  have hpart (L : ℂ →L[ℝ] ℝ) : T (postcompCLM (𝕜 := ℝ) L ψ) =
      ∫ y, T (postcompCLM (𝕜 := ℝ) L (f y)) ∂μ := by
    refine T.apply_eq_integral_of_continuous_iteratedFDeriv hKΩ
      (f := fun y ↦ postcompCLM (𝕜 := ℝ) L (f y)) (fun y ↦ ?_) (fun k ↦ ?_) (fun x ↦ ?_)
    · exact (tsupport_postcompCLM_subset L _).trans (hfK y)
    · have h (p : Y × E) : iteratedFDeriv ℝ k (postcompCLM (𝕜 := ℝ) L (f p.1)) p.2 =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (f p.1) p.2) := by
        rw [postcompCLM_apply]
        exact L.iteratedFDeriv_comp_left (f p.1).contDiff.contDiffAt (mod_cast le_top)
      simp only [h]
      exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) ℂ ℝ
        L).continuous.comp (hf k)
    · have hc : Continuous fun y ↦ f y x := by
        have h0 := (hf 0).comp (continuous_id.prodMk (continuous_const (y := x)))
        simpa only [Function.comp_def, id_eq, iteratedFDeriv_zero_apply] using
          (continuous_eval_const (fun _ : Fin 0 ↦ (0 : E))).comp h0
      rw [postcompCLM_apply, Function.comp_apply, hψ, ← L.integral_comp_comm
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
      simp only [postcompCLM_apply, Function.comp_apply]
  have hint (L : ℂ →L[ℝ] ℝ) : Integrable (fun y ↦ T (postcompCLM (𝕜 := ℝ) L (f y))) μ :=
    (T.continuous.comp ((postcompCLM (𝕜 := ℝ) L).continuous.comp
      (TestFunction.continuous_of_continuous_iteratedFDeriv K.isCompact hKΩ hfK fun k _ ↦ hf k)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [complexPairing_apply, hpart, hpart, ← integral_const_mul,
    ← integral_add (hint _) ((hint _).const_mul Complex.I)]
  simp only [complexPairing_apply]

end ParametricIntegral

end Distribution

namespace ContinuousLinearMap

open MeasureTheory Function TestFunction

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens E}
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

end ContinuousLinearMap
