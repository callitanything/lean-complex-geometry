/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Translation
public import TauCeti.Analysis.Normed.Module.Alternating.Curry

/-!
# Pullback of test forms and pushforward of currents

Let `Ω ⊆ E` and `Ω' ⊆ E'` be open subsets of real normed spaces, and let `Φ : E → E'` be smooth
on `Ω` and *proper from `Ω` to `Ω'`*: the set `Ω ∩ Φ ⁻¹' K` is compact for every compact
`K ⊆ Ω'`. The pullback of a test `k`-form `ω` on `Ω'` is the test `k`-form on `Ω`
`(Φ^* ω) x = ω (Φ x) ∘ (DΦ x, …, DΦ x)` for `x ∈ Ω`, extended by zero off `Ω`. Nothing is
assumed about `Φ` off `Ω`, so `Φ` may be a chart transition or a smooth map defined only on `Ω`.

The pullback `TestFunction.pullbackCLM` is continuous for the LF topology of test functions. So
the pushforward of a current `T` on `Ω` (a continuous linear functional on test forms) is the
current `Φ_# T = T ∘ Φ^*` on `Ω'`. Pullback commutes with the exterior derivative, hence
pushforward commutes with the boundary `∂T = T ∘ d`. A bound `‖DΦ‖ ≤ L` on `Ω` gives
`M(Φ_# T) ≤ L ^ k M(T)`.

Multiplying by a test function `χ` on `Ω` removes the need for properness: the pullback with a
cutoff `χ Φ^* ω` is a test form supported in `tsupport χ` for every map `Φ` smooth on `Ω`. It is
used to push forward currents whose support is compact, see
`TauCeti.Analysis.Distribution.CutoffPushforward`.

## Main declarations

* `TestFunction.pullbackCLM`: the pullback of test forms along a smooth map proper from `Ω` to
  `Ω'`, as a continuous linear map.
* `TestFunction.pullbackCLM_apply_of_mem`, `TestFunction.pullbackCLM_apply_of_notMem`: its values.
* `TestFunction.tsupport_pullbackCLM_subset`: `supp Φ^* ω ⊆ Ω ∩ Φ ⁻¹' supp ω`.
* `TestFunction.pullbackCLM_id`, `TestFunction.pullbackCLM_comp`: functoriality; the identity
  map pulls back by extension by zero.
* `TestFunction.extDerivCLM_pullbackCLM`: `d (Φ^* ω) = Φ^* (d ω)`.
* `ContinuousLinearMap.comp_pullbackCLM_comp_extDerivCLM`: `∂ (Φ_# T) = Φ_# (∂ T)`.
* `Distribution.mass_comp_pullbackCLM_le`: `M(Φ_# T) ≤ L ^ k M(T)` when `‖DΦ‖ ≤ L` on `Ω`.
* `Distribution.HasLocallyFiniteMass.comp_pullbackCLM`: pushforward preserves locally finite
  mass.
* `TestFunction.cutoffPullbackCLM`: the pullback with a cutoff `ω ↦ χ Φ^* ω`, as a continuous
  linear map, with its values `TestFunction.cutoffPullbackCLM_apply`.
* `TestFunction.cutoffPullbackCLM_apply_eq_zero_of_finrank_range_lt`: it vanishes where `DΦ` has
  rank less than the degree.
* `TestFunction.extDerivCLM_cutoffPullbackCLM_apply`: `d (χ Φ^* ω) = χ Φ^* (d ω)` at every point
  near which `χ = 1`.
* `TestFunction.cutoffPullbackCLM_cutoffPullbackCLM`: composition of pullbacks with cutoffs.
* `TestFunction.cutoffCompCLM`: the composition with a cutoff `f ↦ χ (f ∘ Φ)` of test functions,
  the pullback with a cutoff of `0`-forms, with its values `TestFunction.cutoffCompCLM_apply`,
  its composition laws `TestFunction.cutoffCompCLM_cutoffCompCLM` and
  `TestFunction.cutoffCompCLM_cutoffCompCLM_of_eqOn`, and its commutation
  `TestFunction.postcompCLM_cutoffCompCLM` with postcomposition, and
  `TestFunction.cutoffCompCLM_eventuallyEq`: it agrees with `f ∘ Φ` where `χ` is one. It is used
  to push forward distributions.

## Implementation notes

Continuity is checked on each space of tests supported in a fixed compact `K ⊆ Ω'`, whose
pullbacks are supported in the compact set `Ω ∩ Φ ⁻¹' K`. There the derivatives of `Φ^* ω` are
bounded by those of `ω`, through the Leibniz bound `norm_iteratedFDerivWithin_clm_apply` and the
Faà di Bruno bound `norm_iteratedFDerivWithin_comp_le`. The pointwise naturality of the exterior
derivative is Mathlib's `extDeriv_pullback`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (the pushforward of a current).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2.
-/

public section

noncomputable section

open Set Filter TopologicalSpace ContinuousAlternatingMap
open scoped Distributions Topology Nat NNReal ENNReal BoundedContinuousFunction

namespace TestFunction

variable {E E' E'' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {Ω' : Opens E'} {Ω'' : Opens E''} {Φ : E → E'} {k : ℕ}

section Pointwise

/-- The pointwise pullback of a `k`-form `ω` on `E'` along `Φ`, extended by zero off `Ω`. -/
private def pullbackFun (Ω : Opens E) (Φ : E → E') (ω : E' → E' [⋀^Fin k]→L[ℝ] F) :
    E → E [⋀^Fin k]→L[ℝ] F :=
  (Ω : Set E).indicator fun x ↦ compContinuousLinearMapCLM (fderiv ℝ Φ x) (ω (Φ x))

/-- On `Ω`, the pullback is given by the formula without extension by zero. -/
private theorem pullbackFun_eventuallyEq {ω : E' → E' [⋀^Fin k]→L[ℝ] F} {x : E} (hx : x ∈ Ω) :
    pullbackFun Ω Φ ω =ᶠ[𝓝 x] fun y ↦ compContinuousLinearMapCLM (fderiv ℝ Φ y) (ω (Φ y)) := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

private theorem pullbackFun_add (ω η : E' → E' [⋀^Fin k]→L[ℝ] F) :
    pullbackFun Ω Φ (ω + η) = pullbackFun Ω Φ ω + pullbackFun Ω Φ η := by
  ext x : 1
  by_cases hx : x ∈ Ω <;> simp [pullbackFun, hx, -compContinuousLinearMapCLM_apply]

private theorem pullbackFun_smul (c : ℝ) (ω : E' → E' [⋀^Fin k]→L[ℝ] F) :
    pullbackFun Ω Φ (c • ω) = c • pullbackFun Ω Φ ω := by
  ext x : 1
  by_cases hx : x ∈ Ω <;> simp [pullbackFun, hx, -compContinuousLinearMapCLM_apply]

/-- The pointwise pullback of a smooth form is smooth at each point of `Ω`. -/
private theorem contDiffAt_pullbackFun (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    {ω : E' → E' [⋀^Fin k]→L[ℝ] F} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) {x : E} (hx : x ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pullbackFun Ω Φ ω) x :=
  ((hΦ.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)).differentialForm_pullback
    hω.contDiffAt |>.congr_of_eventuallyEq (pullbackFun_eventuallyEq hx)

/-- On a compact subset of `Ω`, the `i`-th derivative of a pullback is bounded by a constant
times a bound for the first `i` derivatives of the form. -/
private theorem exists_norm_iteratedFDeriv_pullbackFun_le (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    {C : Set E} (hC : IsCompact C) (hCΩ : C ⊆ Ω) (i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ω : E' → E' [⋀^Fin k]→L[ℝ] F), ContDiff ℝ (⊤ : ℕ∞) ω → ∀ B : ℝ,
      (∀ j ≤ i, ∀ y, ‖iteratedFDeriv ℝ j ω y‖ ≤ B) →
      ∀ x ∈ C, ‖iteratedFDeriv ℝ i (pullbackFun Ω Φ ω) x‖ ≤ A * B := by
  have hM : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ (compContinuousLinearMapCLM (fderiv ℝ Φ y) :
      (E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F)) Ω :=
    (contDiff_compContinuousLinearMapCLM _).comp_contDiffOn
      (hΦ.fderiv_of_isOpen Ω.isOpen (by simp))
  -- Bounds on `C` for the derivatives of `y ↦ (DΦ y)^*` and of `Φ`; the latter are made uniform
  -- in the order `l ≤ i`, as the Faà di Bruno bound requires.
  choose R₁ hR₁ using fun j ↦ hC.exists_bound_of_continuousOn
    ((hM.continuousOn_iteratedFDerivWithin (m := j) (by simp) Ω.isOpen.uniqueDiffOn).mono hCΩ)
  choose R₂ hR₂ using fun l ↦ hC.exists_bound_of_continuousOn
    ((hΦ.continuousOn_iteratedFDerivWithin (m := l) (by simp) Ω.isOpen.uniqueDiffOn).mono hCΩ)
  set D := 1 + ∑ l ∈ Finset.range (i + 1), |R₂ l|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hD {l : ℕ} (hl : l ≤ i) {x : E} (hx : x ∈ C) :
      ‖iteratedFDerivWithin ℝ l Φ Ω x‖ ≤ D :=
    (hR₂ l x hx).trans <| (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun l ↦ |R₂ l|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * |R₁ j| * ((i - j)! * D ^ (i - j)),
    Finset.sum_nonneg fun j _ ↦ by positivity, fun ω hω B hB x hx ↦ ?_⟩
  have hxΩ : x ∈ Ω := hCΩ hx
  rw [((pullbackFun_eventuallyEq hxΩ).iteratedFDeriv ℝ i).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen i Ω.isOpen hxΩ, Finset.sum_mul]
  refine (norm_iteratedFDerivWithin_clm_apply hM (hω.comp_contDiffOn hΦ)
    Ω.isOpen.uniqueDiffOn hxΩ (by simp)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  -- Faà di Bruno: the derivatives of `ω ∘ Φ` are controlled by those of `ω` and of `Φ`.
  have hcomp : ‖iteratedFDerivWithin ℝ (i - j) (ω ∘ Φ) Ω x‖ ≤ (i - j)! * B * D ^ (i - j) :=
    norm_iteratedFDerivWithin_comp_le hω.contDiffOn hΦ (by simp) uniqueDiffOn_univ
      Ω.isOpen.uniqueDiffOn (mapsTo_univ _ _) hxΩ
      (fun l hl ↦ by rw [iteratedFDerivWithin_univ]; exact hB l (by omega) _)
      (fun l hl _ ↦ (hD (by omega) hx).trans (le_self_pow₀ hD1 (by omega)))
  calc (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j _ Ω x‖ *
        ‖iteratedFDerivWithin ℝ (i - j) (fun y ↦ ω (Φ y)) Ω x‖
      ≤ (i.choose j : ℝ) * |R₁ j| * ((i - j)! * B * D ^ (i - j)) := by
        gcongr
        exacts [(hR₁ j x hx).trans (le_abs_self _), hcomp]
    _ = (i.choose j : ℝ) * |R₁ j| * ((i - j)! * D ^ (i - j)) * B := by ring

end Pointwise

section SupportedIn

end SupportedIn

variable {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}

section CutoffPullback

/-! ### Pullback with a cutoff

A test function `χ` on `Ω` localizes the pullback: `χ Φ^* ω` is supported in the compact set
`tsupport χ` whatever `Φ` does, so no properness of `Φ` is needed. Precomposing a current on `Ω`
with this map gives its pushforward along `Φ` when `χ = 1` on a neighborhood of the current's
support. -/

/-- A cutoff pullback of a smooth form is smooth. -/
private theorem contDiff_smul_pullbackFun (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) (χ : 𝓓(Ω, ℝ))
    {ω : E' → E' [⋀^Fin k]→L[ℝ] F} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) :
    ContDiff ℝ (⊤ : ℕ∞) (⇑χ • pullbackFun Ω Φ ω) :=
  ContDiffOn.contDiff_smul_of_tsupport_subset
    (fun _ hx ↦ (contDiffAt_pullbackFun hΦ hω hx).contDiffWithinAt) Ω.isOpen
    χ.contDiff.contDiffOn χ.tsupport_subset

/-- The `i`-th derivative of a cutoff pullback is bounded by a constant times a bound for the
first `i` derivatives of the form. -/
private theorem exists_norm_iteratedFDeriv_smul_pullbackFun_le (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (χ : 𝓓(Ω, ℝ)) (i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ω : E' → E' [⋀^Fin k]→L[ℝ] F), ContDiff ℝ (⊤ : ℕ∞) ω → ∀ B : ℝ,
      (∀ j ≤ i, ∀ y, ‖iteratedFDeriv ℝ j ω y‖ ≤ B) →
      ∀ x, ‖iteratedFDeriv ℝ i (⇑χ • pullbackFun Ω Φ ω) x‖ ≤ A * B := by
  have hC : IsCompact (tsupport χ) := χ.hasCompactSupport
  choose A hA h using fun j ↦
    exists_norm_iteratedFDeriv_pullbackFun_le (k := k) (F := F) hΦ hC χ.tsupport_subset j
  choose R hR using fun j ↦ hC.exists_bound_of_continuousOn
    (χ.contDiff.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * |R j| * A (i - j),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hA _), fun ω hω B hB x ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  by_cases hx : x ∈ tsupport χ
  · have hxΩ : x ∈ Ω := χ.tsupport_subset hx
    -- The Leibniz rule on the open set `Ω`, where the pullback is smooth.
    rw [← iteratedFDerivWithin_of_isOpen i Ω.isOpen hxΩ, Finset.sum_mul]
    refine (norm_iteratedFDerivWithin_smul_le χ.contDiff.contDiffOn
      (fun y hy ↦ (contDiffAt_pullbackFun hΦ hω hy).contDiffWithinAt) Ω.isOpen.uniqueDiffOn hxΩ
      (by simp)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [iteratedFDerivWithin_of_isOpen _ Ω.isOpen hxΩ,
      iteratedFDerivWithin_of_isOpen _ Ω.isOpen hxΩ]
    calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ x‖ *
          ‖iteratedFDeriv ℝ (i - j) (pullbackFun Ω Φ ω) x‖
        ≤ (i.choose j : ℝ) * |R j| * (A (i - j) * B) := by
          gcongr
          exacts [(hR j x hx).trans (le_abs_self _),
            h (i - j) ω hω B (fun l hl y ↦ hB l (by omega) y) x hx]
      _ = (i.choose j : ℝ) * |R j| * A (i - j) * B := by ring
  · -- Off `tsupport χ` the cutoff pullback vanishes near `x`.
    have hev : ⇑χ • pullbackFun Ω Φ ω =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hA _)) hB0

/-- The cutoff pullback of tests supported in a compact `K ⊆ E'`, which are supported in the
compact set `tsupport χ`. -/
private def cutoffPullbackSupportedInCLM (χ : 𝓓(Ω, ℝ)) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (K : Compacts E') :
    𝓓_{K}(E', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ]
      𝓓_{⟨tsupport χ, χ.hasCompactSupport⟩}(E, E [⋀^Fin k]→L[ℝ] F) :=
  letI P : 𝓓_{K}(E', E' [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ]
      𝓓_{⟨tsupport χ, χ.hasCompactSupport⟩}(E, E [⋀^Fin k]→L[ℝ] F) :=
    { toFun ω := ⟨⇑χ • pullbackFun Ω Φ ω, contDiff_smul_pullbackFun hΦ χ ω.contDiff,
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
      map_add' ω η := ContDiffMapSupportedIn.ext fun x ↦
        congrFun ((congrArg (⇑χ • ·) (pullbackFun_add ω η)).trans (smul_add _ _ _)) x
      map_smul' c ω := ContDiffMapSupportedIn.ext fun x ↦
        congrFun ((congrArg (⇑χ • ·) (pullbackFun_smul c ω)).trans (smul_comm _ _ _)) x }
  { toLinearMap := P
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
      obtain ⟨A, hA, h⟩ := exists_norm_iteratedFDeriv_smul_pullbackFun_le (k := k) (F := F) hΦ χ i
      refine ⟨Finset.range (i + 1), A, fun ω ↦ ((P ω).seminorm_le_iff ℝ
        (mul_nonneg hA (apply_nonneg _ _)) i).2 fun _ x _ ↦
          h ω ω.contDiff _ (fun j hj y ↦ ?_) x⟩
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) }

/-- The **pullback with a cutoff** `ω ↦ χ Φ^* ω` of test `k`-forms on `Ω'` along a map `Φ` smooth
on `Ω`, where `χ` is a test function on `Ω`: its value at `x` is
`χ x • ω (Φ x) ∘ (DΦ x, …, DΦ x)` (`TestFunction.cutoffPullbackCLM_apply`). It is supported in
`tsupport χ`, so `Φ` need not be proper, and nothing is assumed about where `Φ` maps `Ω`. For a
current `T` on `Ω` whose support lies in the interior of `{χ = 1}`, `T ∘ (χ Φ^*)` is the
pushforward of `T` along `Φ`; it does not depend on such `χ` and agrees with `T ∘ Φ^*` when `Φ` is
proper (see `TauCeti.Analysis.Distribution.CutoffPushforward`). -/
def cutoffPullbackCLM (χ : 𝓓(Ω, ℝ)) (Φ : E → E') (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) :
    𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) :=
  letI T (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) :=
    ⟨⇑χ • pullbackFun Ω Φ ω, contDiff_smul_pullbackFun hΦ χ ω.contDiff,
      χ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans χ.tsupport_subset⟩
  TestFunction.limitCLM ℝ T
    (fun K _ ↦ ofSupportedInCLM ℝ χ.tsupport_subset ∘L cutoffPullbackSupportedInCLM χ hΦ K)
    (fun _ _ _ ↦ rfl)

variable {χ : 𝓓(Ω, ℝ)} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}

/-- The pullback with a cutoff is `x ↦ χ x • ω (Φ x) ∘ (DΦ x, …, DΦ x)`. -/
@[simp]
theorem cutoffPullbackCLM_apply (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) (x : E) :
    cutoffPullbackCLM χ Φ hΦ ω x = χ x • (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
  -- By construction, the value is the pointwise product of `χ` with the pointwise pullback.
  change χ x • pullbackFun Ω Φ ω x = _
  by_cases hx : x ∈ Ω
  · simp [pullbackFun, hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (χ.tsupport_subset h)]

/-- The **composition with a cutoff** `f ↦ χ (f ∘ Φ)` of test functions on `Ω'` with a map `Φ`
smooth on `Ω`, where `χ` is a test function on `Ω`: its value at `x` is `χ x • f (Φ x)`
(`TestFunction.cutoffCompCLM_apply`). It is the pullback with a cutoff of test `0`-forms, read
through the identification of `0`-forms with their values. -/
def cutoffCompCLM (χ : 𝓓(Ω, ℝ)) (Φ : E → E') (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) :
    𝓓(Ω', F) →L[ℝ] 𝓓(Ω, F) :=
  (postcompCLE (Ω := Ω) (n := ⊤)
      (constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv.symm).toContinuousLinearMap ∘L
    cutoffPullbackCLM χ Φ hΦ ∘L
    (postcompCLE (Ω := Ω') (n := ⊤)
      (constOfIsEmptyLIE ℝ E' F (Fin 0)).toContinuousLinearEquiv).toContinuousLinearMap

/-- The composition with a cutoff is `x ↦ χ x • f (Φ x)`. -/
@[simp]
theorem cutoffCompCLM_apply (f : 𝓓(Ω', F)) (x : E) :
    cutoffCompCLM χ Φ hΦ f x = χ x • f (Φ x) := by
  simp [cutoffCompCLM]

end CutoffPullback

end TestFunction

namespace ContinuousLinearMap

open TestFunction

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {Ω : Opens E} {Ω' : Opens E'} {Φ : E → E'} {k : ℕ} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}

end ContinuousLinearMap

namespace Distribution

open TestFunction

variable {E E' F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens E} {Ω' : Opens E'} {Φ : E → E'} {k : ℕ} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}
  {𝓕 : Type*} [FunLike 𝓕 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) V]
  [LinearMapClass 𝓕 ℝ 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) V]

end Distribution
