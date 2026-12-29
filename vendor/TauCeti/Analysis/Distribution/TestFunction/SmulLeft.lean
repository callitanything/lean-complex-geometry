/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/SmulLeft.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Distribution.TestFunction.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Translation
public import TauCeti.Analysis.Normed.Module.Alternating.Curry

/-!
# Smooth multiplication of test forms and the Leibniz rule for currents

For an open set `Ω` of a real normed space `E`, a smooth function `f : E → ℝ` acts on test
functions on `Ω` by pointwise multiplication, and a smooth covector field `α : E → E →L[ℝ] ℝ`
acts on test `k`-forms by the wedge product `ω ↦ α ∧ ω`, with values in test `(k + 1)`-forms.
Both are continuous linear maps for the LF topology: the first is Mathlib's
`TestFunction.smulLeftCLM`, the second is built from Mathlib's `TestFunction.bilinLeftCLM`. They
do not enlarge supports and commute with extension of test
functions to a larger open set. In a finite-dimensional space, multiplication by a function that
is `C^n` on `Ω` only, with no condition off `Ω`, is also a continuous linear map: on the tests
supported in a compact `K ⊆ Ω` it is multiplication by a globally `C^n` function equal to it near
`K`.

The exterior derivative satisfies the Leibniz rule `d (f ω) = df ∧ ω + f dω` on test forms.
Transposing, for a current `T` (a continuous linear functional on test `(k + 1)`-forms), the
current `fT = T ∘ (f ·)` has boundary
`∂(fT) = f ∂T - T ⌞ df`, where `∂T = T ∘ d` and `(T ⌞ df) ω = T (df ∧ ω)`.

The wedge `α ∧ ω` with a one-form is the alternatization of `v ↦ α v • ω`, the operation through
which Mathlib's `extDeriv` is defined, so that it lands in degree `k + 1` like the exterior
derivative. `ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply` identifies it with
the paired wedge `ContinuousAlternatingMap.pairedWedge` of the one-form `α` with `ω`.

## Main declarations

* `TestFunction.tsupport_smulLeftCLM_subset`, `TestFunction.smulLeftCLM_monoCLM`: Mathlib's
  multiplication `φ ↦ f φ` of test functions does not enlarge supports and commutes with extension
  of test functions.
* `TestFunction.smulLeftCLM_of_not_contDiff`: Mathlib's multiplication is zero on a multiplier
  that is not `C^n`.
* `TestFunction.smulLeftCLM_const`: multiplication by a constant function is scalar
  multiplication.
* `TestFunction.smulLeftCLMOfContDiffOn`: multiplication `φ ↦ g φ` of test functions on `Ω` by a
  function `C^n` on `Ω` only, which depends only on the values of the multiplier on `Ω`
  (`TestFunction.smulLeftCLMOfContDiffOn_congr`).
* `TestFunction.norm_iteratedFDeriv_smulLeftCLM_le`: the Leibniz bound for `a Ψ` when the
  derivatives of `a` are only controlled on a set containing the support of `Ψ`.
* `TestFunction.exists_mul_eq_of_forall_ne_zero`: a test function divided by a smooth function
  that does not vanish near its support is a test function, with derivative bounds.
* `TestFunction.exists_sum_mul_eq_ite_of_forall_det_ne_zero`: the same for a matrix of smooth
  functions whose determinant does not vanish near the support: the columns of `A⁻¹ φ` are test
  functions, with derivative bounds.
* `TestFunction.hasTemperateGrowth_mul`: the product `χ f` of a complex test function with a
  smooth function has temperate growth.
* `TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset`: the pairing `x ↦ A x (φ x)`
  of a test function on `Ω'` with a smooth operator field is a test function on any open `Ω`
  containing `tsupport A ∩ Ω'`.
* `TestFunction.exists_divergenceCLM_smul_eq`: the bounded test field for the divergence
  product rule.
* `TestFunction.oneFormWedgeCLM`: the wedge `ω ↦ α ∧ ω` of test forms with a smooth one-form.
* `TestFunction.norm_oneFormWedgeCLM_apply_le`: the pointwise bound
  `‖(α ∧ ω) x‖ ≤ (k + 1) ‖α x‖ ‖ω x‖`, with its extended-norm form
  `TestFunction.enorm_oneFormWedgeCLM_apply_le`.
* `TestFunction.extDerivCLM_smulLeftCLM`: the Leibniz rule `d (f ω) = df ∧ ω + f dω`.
* `ContinuousLinearMap.comp_smulLeftCLM_comp_extDerivCLM`: the boundary of a smooth multiple of
  a current, `∂(fT) = f ∂T - T ⌞ df`.
* `ContDiffMapSupportedIn.seminorm_bilinLeftCLM_mul_le`: the Leibniz bound
  `N_i(χ g) ≤ 2 ^ k N_k(χ) M` for the product of a complex smooth function `χ` supported in a
  compact set with a smooth function `g` whose derivatives of order at most `k` are bounded by `M`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousAlternatingMap
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' : Opens E} {n : ℕ∞} {k : ℕ}

section SmulLeft

/-- Mathlib's `TestFunction.smulLeftCLM` takes the junk value `0` on a multiplier that is not
`C^n`. -/
@[simp]
theorem smulLeftCLM_of_not_contDiff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ¬ ContDiff ℝ n g) :
    smulLeftCLM Ω F n g = 0 := by
  simp [smulLeftCLM, hg]

variable {f g : E → ℝ}

/-- Multiplying by a function does not enlarge the support of a test function. This holds for
every `f`, since Mathlib's `TestFunction.smulLeftCLM` is zero when `f` is not `C^n`. -/
theorem tsupport_smulLeftCLM_subset (f : E → ℝ) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (smulLeftCLM Ω F n f φ : E → F) ⊆ tsupport f ∩ tsupport φ := by
  by_cases hf : ContDiff ℝ n f
  · exact tsupport_subset_inter_of_apply_eq_smul (smulLeftCLM_apply_apply hf φ)
  · simp [smulLeftCLM_of_not_contDiff hf]

end SmulLeft

section Bounds

open Set
open scoped ContDiff

end Bounds

section SmulLeftOfContDiffOn

open Set

variable [FiniteDimensional ℝ E] {f g : E → ℝ}

/-- A globally `C^n` function that agrees with `g` near the compact set `K ⊆ Ω`. -/
private noncomputable def extendOn (hg : ContDiffOn ℝ n g Ω) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) : E → ℝ :=
  (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose

private theorem contDiff_extendOn (hg : ContDiffOn ℝ n g Ω) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) : ContDiff ℝ n (extendOn hg hK) :=
  (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose_spec.1

private theorem extendOn_eventuallyEq (hg : ContDiffOn ℝ n g Ω) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) {x : E} (hx : x ∈ (K : Set E)) : extendOn hg hK =ᶠ[nhds x] g := by
  obtain ⟨-, -, -, -, h⟩ :=
    (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose_spec
  exact h x hx

/-- **Multiplication by a function `C^n` on `Ω`**, `φ ↦ g φ`, as a continuous linear map on the
`C^n` test functions on `Ω`. Nothing is required of `g` off `Ω`; when `g` is `C^n` on all of `E`
this is `TestFunction.smulLeftCLM` (`TestFunction.smulLeftCLMOfContDiffOn_eq_smulLeftCLM`). On the
tests supported in a compact `K ⊆ Ω` it is multiplication by a globally `C^n` function that agrees
with `g` near `K`. -/
noncomputable def smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) :
    𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F) :=
  TestFunction.limitCLM ℝ (fun φ ↦ (exists_coe_eq_smul_of_contDiffOn hg φ).choose)
    (fun K hK ↦ smulLeftCLM Ω F n (extendOn hg hK) ∘L ofSupportedInCLM ℝ hK)
    (fun K hK φ ↦ by
      ext x
      rw [ContinuousLinearMap.comp_apply, smulLeftCLM_apply_apply (contDiff_extendOn hg hK),
        (exists_coe_eq_smul_of_contDiffOn hg _).choose_spec, coe_ofSupportedInCLM]
      by_cases hx : x ∈ (K : Set E)
      · rw [(extendOn_eventuallyEq hg hK hx).eq_of_nhds, coe_ofSupportedIn]
      · simp [φ.zero_on_compl hx])

@[simp]
theorem smulLeftCLMOfContDiffOn_apply (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) (x : E) :
    smulLeftCLMOfContDiffOn hg φ x = g x • φ x := by
  rw [smulLeftCLMOfContDiffOn, limitCLM_apply, (exists_coe_eq_smul_of_contDiffOn hg φ).choose_spec]

/-- For a function `C^n` on all of `E`, multiplication by it is `TestFunction.smulLeftCLM`. -/
theorem smulLeftCLMOfContDiffOn_eq_smulLeftCLM (hg : ContDiff ℝ n g) :
    (smulLeftCLMOfContDiffOn hg.contDiffOn : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      smulLeftCLM Ω F n g := by
  ext φ x
  simp [hg]

end SmulLeftOfContDiffOn

section ClmApply

open Function Set
open scoped ContDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

end ClmApply

section OneFormWedge

variable {α : E → E →L[ℝ] ℝ}

end OneFormWedge

section Leibniz

variable {f : E → ℝ}

end Leibniz

end TestFunction

namespace ContinuousLinearMap

open TestFunction
open scoped Distributions

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] {Ω : TopologicalSpace.Opens E} {k : ℕ} {f : E → ℝ}

end ContinuousLinearMap

namespace ContDiffMapSupportedIn

open TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

/-- The `C^i` seminorms, `i ≤ k`, of `χ g` are bounded by `2 ^ k N_k(χ) M` when `M` bounds the
derivatives of `g` of order at most `k`. -/
theorem seminorm_bilinLeftCLM_mul_le (χ : 𝓓_{K}(E, ℂ)) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    {k : ℕ} {M : ℝ} (hM : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) {i : ℕ} (hi : i ≤ k) :
    N[ℂ]_{K, i} (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg χ) ≤
      2 ^ k * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le k) 0)
  refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) i _).2 fun x _ ↦ ?_
  rw [bilinLeftCLM_apply]
  simp only [ContinuousLinearMap.mul_apply']
  refine (norm_iteratedFDeriv_mul_le χ.contDiff hg x (mod_cast le_top)).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ * M := by
        gcongr with j hj
        · exact (norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
            (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2
              ((Finset.mem_range_succ_iff.1 hj).trans hi)))
        · exact hM _ ((Nat.sub_le i j).trans hi) x
    _ = 2 ^ i * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ _ := by gcongr; exact one_le_two

end ContDiffMapSupportedIn

namespace TestFunction

open Function Set TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end TestFunction
