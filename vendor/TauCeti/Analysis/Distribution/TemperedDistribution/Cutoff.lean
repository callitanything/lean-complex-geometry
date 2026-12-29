/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TemperedDistribution/Cutoff.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cut-off distributions as tempered distributions

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real normed space
`E`, and `φ` a complex test function on `Ω`. The product `φ T` is a compactly supported
distribution, and it extends to the tempered distribution

`Distribution.cutoffTempered T φ : ψ ↦ T (φ ψ)`

on all of `E`: the product of `φ` with a Schwartz function `ψ` is a test function on `Ω`, and
since `T` has finite order on the support of `φ`, the pairing `T (φ ψ)` is bounded by finitely
many Schwartz seminorms of `ψ`. This is the passage from distributions on open sets to the
Fourier analysis of tempered distributions, and in particular to Mathlib's Bessel-potential
spaces `H^s`: `φ T ∈ H^s` is a statement about `Distribution.cutoffTempered T φ`.

The extension is unique: a tempered distribution is determined by its values on real compactly
supported Schwartz functions (`TemperedDistribution.ext_real`), on which it must be `T (φ ψ)`. It
only depends on the cutoff near the support of `T`.

Cutting off commutes with the operations of differential operators up to derivatives of the
cutoff: multiplication by a smooth function moves into the cutoff, derivatives obey the Leibniz
rule `∂_v (φ T) = (∂_v φ) T + φ ∂_v T`, and where a second cutoff `χ` equals one, the derivatives
of `χ T` are those of `T`. These identities let a differential operator acting on a distribution
on `Ω` be replaced by one acting on the tempered distribution `χ T`.

## Main declarations

* `Distribution.cutoffTempered T φ`: the tempered distribution `φ T`.
* `Distribution.cutoffTempered_def`, `Distribution.cutoffTempered_apply`: its value `T (φ ψ)` on
  a Schwartz function `ψ`.
* `Distribution.eq_cutoffTempered_of_forall`: uniqueness of the extension.
* `Distribution.cutoffTempered_apply_congr`: `φ T` only sees the values of a Schwartz function on
  `tsupport φ`.
* `Distribution.cutoffTempered_congr`: independence of the cutoff near the support of `T`.
* `Distribution.cutoffTempered_zero`, `Distribution.cutoffTempered_add`,
  `Distribution.cutoffTempered_smul`, `Distribution.cutoffTempered_sum`: `φ T` is linear in `T`.
* `Distribution.cutoffTempered_mapCLM_conjCLE`: cutting off the complex conjugate of `T` by `φ`
  is conjugating the cut-off of `T` by `conj ∘ φ`.
* `Distribution.cutoffTempered_eq_zero_of_disjoint`: `φ T = 0` when `φ` vanishes near the support
  of `T`.
* `Distribution.cutoffTempered_induction`: a property of tempered distributions that holds for `0`
  and is preserved by sums passes from the cut-off distributions `ψ T` with `ψ` supported near
  each point of the support of `χ` to `χ T`.
* `Distribution.cutoffTempered_smulLeftCLM`: `φ (g T) = (g φ) T` for a smooth real `g`.
* `Distribution.cutoffTempered_restrictCLM`: cutting off the restriction of `T` to an open
  `Ω' ≤ Ω` by `φ` is cutting off `T` by `φ` extended by zero.
* `Distribution.lineDerivOp_cutoffTempered`: the Leibniz rule for `φ T`.
* `Distribution.smulLeftCLM_cutoffTempered`,
  `Distribution.smulLeftCLM_iteratedLineDerivOp_cutoffTempered`: if `χ = 1` on the support of
  `φ`, then `φ (χ T) = φ T` and `φ ∂^m (χ T) = φ ∂^m T`.
* `Distribution.sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered`: cutting off a finite sum of
  iterated derivatives with smooth coefficients.
* `Distribution.smulLeftCLM_cutoffTempered_of_eqOn_one`: if `g = 1` on the support of `φ`, then
  `g (φ T) = φ T`.
* `Distribution.smulLeftCLM_cutoffTempered_of_mul_eq`: if `g φ = χ`, then `g (φ T) = χ T`.
* `Distribution.cutoffTempered_toDistribution`: for a tempered distribution `u`, restricted to `Ω`
  by `TemperedDistribution.toDistribution`, the tempered distribution `φ u` is the product of `u`
  with `φ`.
* `Distribution.isVanishingOn_sub_toDistribution_cutoffTempered`: `χ T` agrees with `T` where
  `χ = 1`.
* `Distribution.restrictCLM_toDistribution_cutoffTempered`: on an open set where `χ = 1`, the
  restriction of `χ T` to any larger open set, for instance to all of `E`, agrees with `T`.
* `Distribution.exists_mem_nhds_forall_cutoffTempered_restrictCLM_iff`,
  `Distribution.exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero` and their companions:
  the basic properties of the local predicate "`P (ψ T)` for every test function `ψ` supported
  near `x`", for a property `P` of tempered distributions, from which local regularity on a scale
  of function spaces is built.
* `Distribution.cutoffTempered_ofFun_apply`, `Distribution.cutoffTempered_ofFun_eq`,
  `Distribution.ae_eq_of_cutoffTempered_ofFun_eq`: for the distribution `T` of a locally
  integrable function `f`, `φ T` is the tempered distribution of the function `φ f`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.3 (the order of a
  compactly supported distribution) and §7.1 (compactly supported distributions are tempered).
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace TestFunction MeasureTheory
open scoped Distributions Topology SchwartzMap ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-! ### The tempered distribution `φ T` -/

section Cutoff

/-- Since `T` has finite order on the support of `φ`, the pairing `T (φ ψ)` is bounded by finitely
many Schwartz seminorms of `ψ`. -/
private theorem exists_norm_complexPairing_bilinLeftCLM_le (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ ψ : 𝓢(E, ℂ),
      ‖T.complexPairing (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ)‖ ≤
        C * s.sup (schwartzSeminormFamily ℂ E ℂ) ψ := by
  let K : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
  obtain ⟨N, C, -, hC, hT⟩ := T.exists_norm_complexPairing_le (K := K) φ.tsupport_subset
  -- `φ` as a test function supported in `K`, to which the Leibniz bound applies.
  let φK : 𝓓_{K}(E, ℂ) := .of_support_subset φ.contDiff (subset_tsupport φ)
  set A := ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N φK
  set s : Finset (ℕ × ℕ) := (Finset.range (N + 1)).image fun j ↦ (0, j)
  refine ⟨s, C * (2 ^ N * A), by positivity, fun ψ ↦ ?_⟩
  set S := s.sup (schwartzSeminormFamily ℂ E ℂ) ψ
  have hψ (j : ℕ) (hj : j ≤ N) (x : E) : ‖iteratedFDeriv ℝ j ψ x‖ ≤ S :=
    (ψ.norm_iteratedFDeriv_le_seminorm ℂ j x).trans (Seminorm.le_finset_sup_apply
      (p := schwartzSeminormFamily ℂ E ℂ) (x := ψ) (Finset.mem_image_of_mem
        (fun j ↦ ((0 : ℕ), j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  have hφK : ⇑(ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φK) =
      bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ := by
    ext x
    simp [φK]
  have hsupp : tsupport (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ) ⊆ K := by
    simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact tsupport_mul_subset_left
  refine (hT _ hsupp (2 ^ N * A * S) (by positivity) fun i hi x ↦ ?_).trans_eq (by ring)
  rw [← hφK]
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
    (ContDiffMapSupportedIn.seminorm_bilinLeftCLM_mul_le φK (ψ.smooth ⊤) hψ hi)

/-- **The tempered distribution `φ T`.** For a complex distribution `T` on `Ω` and a complex test
function `φ` on `Ω`, the compactly supported distribution `φ T`, extended to the tempered
distribution `ψ ↦ T (φ ψ)` on all of `E`. -/
def cutoffTempered (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) : 𝓢'(E, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
      (fun ψ ↦ T.complexPairing (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ))
      (fun ψ ψ' ↦ by
        rw [← map_add]
        congr 1
        ext x
        simp [mul_add])
      (fun a ψ ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext x
        simp [mul_left_comm])
      (exists_norm_complexPairing_bilinLeftCLM_le T φ)

/-- The defining equation of `Distribution.cutoffTempered`: the value of `φ T` on a Schwartz
function `ψ` is `T` paired with the product `φ ψ`. -/
theorem cutoffTempered_def (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (ψ : 𝓢(E, ℂ)) :
    T.cutoffTempered φ ψ =
      T.complexPairing (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ) :=
  -- Mathlib has no evaluation lemma for `SchwartzMap.mkCLMtoNormedSpace`; it evaluates by
  -- definition, as in Mathlib's own evaluation lemmas for maps built with it.
  (rfl)

/-- The value of `φ T` on a Schwartz function `ψ` is the pairing of `T` with any test function
equal to `φ ψ`. -/
theorem cutoffTempered_apply (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {ψ : 𝓢(E, ℂ)} {χ : 𝓓(Ω, ℂ)}
    (hχ : ∀ x, χ x = φ x * ψ x) : T.cutoffTempered φ ψ = T.complexPairing χ := by
  rw [cutoffTempered_def]
  congr 1
  ext x
  simp [hχ]

/-- **Locality of the cut-off.** The tempered distribution `φ T` only depends on the values of a
Schwartz function on `tsupport φ`. -/
theorem cutoffTempered_apply_congr (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {ψ ψ' : 𝓢(E, ℂ)}
    (h : EqOn ψ ψ' (tsupport φ)) : T.cutoffTempered φ ψ = T.cutoffTempered φ ψ' := by
  rw [cutoffTempered_def, cutoffTempered_def]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
  by_cases hx : x ∈ tsupport φ
  · rw [h hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Uniqueness of the extension.** A tempered distribution which takes the value `T (φ ψ)` on
every real compactly supported Schwartz function `ψ` is `φ T`. -/
theorem eq_cutoffTempered_of_forall [FiniteDimensional ℝ E] (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ))
    {S : 𝓢'(E, ℂ)}
    (hS : ∀ (ψ : 𝓢(E, ℝ)) (χ : 𝓓(Ω, ℂ)), HasCompactSupport ψ → (∀ x, χ x = φ x * ψ x) →
      S (ψ.postcompCLM Complex.ofRealCLM) = T.complexPairing χ) :
    S = T.cutoffTempered φ :=
  TemperedDistribution.ext_real fun ψ hψ ↦ by
    rw [hS ψ (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      ((ψ.postcompCLM Complex.ofRealCLM).smooth ⊤) φ) hψ fun x ↦ by simp, cutoffTempered_def]

/-- **Cutting off a restriction.** For an open set `Ω'` and a test function `φ` on `Ω'`, the
cut-off `φ T|_{Ω'}` of the restriction of `T` is the cut-off of `T` by `TestFunction.monoCLM φ`,
which is `φ` extended by zero to `Ω` when `Ω' ≤ Ω`. -/
theorem cutoffTempered_restrictCLM {Ω' : Opens E} (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω', ℂ)) :
    (restrictCLM T : 𝓓'(Ω', ℂ)).cutoffTempered φ = T.cutoffTempered (monoCLM ℝ φ) := by
  ext ψ
  rw [cutoffTempered_def, cutoffTempered_def, complexPairing_restrictCLM]
  congr 1
  ext x
  by_cases h : Ω' ≤ Ω <;> simp [h, bilinLeftCLM_apply]

/-- The tempered distribution `φ T` is additive in `T`. -/
@[simp]
theorem cutoffTempered_add (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (T + S).cutoffTempered φ = T.cutoffTempered φ + S.cutoffTempered φ := by
  ext ψ
  simp only [add_apply, cutoffTempered_def, complexPairing_add]

/-- The tempered distribution `φ T` is complex-linear in `T`. -/
@[simp]
theorem cutoffTempered_smul (c : ℂ) (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (c • T).cutoffTempered φ = c • T.cutoffTempered φ := by
  ext ψ
  simp only [smul_apply, cutoffTempered_def, complexPairing_smul, smul_eq_mul]

/-- The cutoff of the zero distribution is zero. -/
@[simp]
theorem cutoffTempered_zero (φ : 𝓓(Ω, ℂ)) : (0 : 𝓓'(Ω, ℂ)).cutoffTempered φ = 0 := by
  ext ψ
  simp [cutoffTempered_def, complexPairing_apply]

/-- The tempered distribution `φ T` is additive in `T` over finite sums. -/
@[simp]
theorem cutoffTempered_sum {ι : Type*} (s : Finset ι) (T : ι → 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (∑ i ∈ s, T i).cutoffTempered φ = ∑ i ∈ s, (T i).cutoffTempered φ :=
  map_sum (AddMonoidHom.mk' (fun S : 𝓓'(Ω, ℂ) ↦ S.cutoffTempered φ)
    fun S S' ↦ cutoffTempered_add S S' φ) T s

/-- The tempered distribution `φ T` is additive in the cutoff `φ`. -/
@[simp]
theorem cutoffTempered_add_cutoff (T : 𝓓'(Ω, ℂ)) (φ φ' : 𝓓(Ω, ℂ)) :
    T.cutoffTempered (φ + φ') = T.cutoffTempered φ + T.cutoffTempered φ' := by
  ext ψ
  simp only [add_apply, cutoffTempered_def, map_add]

/-- The tempered distribution `φ T` is additive in the cutoff `φ`, over finite sums. -/
@[simp]
theorem cutoffTempered_sum_cutoff {ι : Type*} (T : 𝓓'(Ω, ℂ)) (s : Finset ι) (φ : ι → 𝓓(Ω, ℂ)) :
    T.cutoffTempered (∑ i ∈ s, φ i) = ∑ i ∈ s, T.cutoffTempered (φ i) :=
  map_sum (AddMonoidHom.mk' T.cutoffTempered T.cutoffTempered_add_cutoff) φ s

/-- The tempered distribution `φ T` is complex-linear in the cutoff `φ`. -/
@[simp]
theorem cutoffTempered_smul_cutoff (T : 𝓓'(Ω, ℂ)) (c : ℂ) (φ : 𝓓(Ω, ℂ)) :
    T.cutoffTempered (c • φ) = c • T.cutoffTempered φ := by
  ext ψ
  simp only [smul_apply, cutoffTempered_def, map_smul, smul_eq_mul]

/-- **From local to global properties of cut-off distributions.** Let `P` be a property of
tempered distributions that holds for `0` and is preserved by sums. If every point of the support
of `χ` has a neighbourhood `U` such that `P (ψ T)` holds for every test function `ψ` supported in
`U`, then `P (χ T)` holds: `χ` is a finite sum of test functions supported in such
neighbourhoods. -/
theorem cutoffTempered_induction (P : 𝓢'(E, ℂ) → Prop) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v)) {T : 𝓓'(Ω, ℂ)} {χ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport χ, ∃ U ∈ 𝓝 x, ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) :
    P (T.cutoffTempered χ) := by
  choose U hU hUP using fun x : tsupport χ ↦ h x x.property
  obtain ⟨t, ψ, hψU, hψχ, -⟩ := χ.exists_sum_subordinate (fun x ↦ interior (U x))
    (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩)⟩
  rw [← hψχ, cutoffTempered_sum_cutoff]
  exact Finset.sum_induction _ P add zero fun i _ ↦ hUP i _ ((hψU i).trans interior_subset)

end Cutoff

section Operations

open LineDeriv
open scoped LineDeriv

/-- Multiplying `T` by a smooth real function `g` before cutting off by `φ` is cutting `T` off by
the test function `g φ`. -/
@[simp]
theorem cutoffTempered_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (T : 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω, ℂ)) :
    (smulLeftCLM Ω ℂ ⊤ g T).cutoffTempered φ =
      T.cutoffTempered (TestFunction.smulLeftCLM _ _ _ g φ) := by
  ext ψ
  rw [cutoffTempered_def, complexPairing_smulLeftCLM hg, cutoffTempered_def]
  congr 1
  ext x
  simp [hg, mul_assoc]

/-- **Changing the cutoff by a multiplier.** If a function `g` of temperate growth satisfies
`g φ = χ`, then `g (φ T) = χ T`. -/
theorem smulLeftCLM_cutoffTempered_of_mul_eq (T : 𝓓'(Ω, ℂ)) {φ χ : 𝓓(Ω, ℂ)} {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (h : ∀ x, g x * φ x = χ x) :
    TemperedDistribution.smulLeftCLM ℂ g (T.cutoffTempered φ) = T.cutoffTempered χ := by
  ext ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_def, cutoffTempered_def]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, ← h x]
  ring

/-- **Cutting off a cut-off distribution.** If `χ = 1` on the support of `φ`, then
`φ (χ T) = φ T`. -/
theorem smulLeftCLM_cutoffTempered (T : 𝓓'(Ω, ℂ)) {χ φ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport φ, χ x = 1) :
    TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) (T.cutoffTempered χ) = T.cutoffTempered φ :=
  smulLeftCLM_cutoffTempered_of_mul_eq T (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)
    fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · rw [h x hx, mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Multiplying a cut-off distribution by a function equal to one on the cutoff.** If a function
`g` of temperate growth equals `1` on the support of `φ`, then `g (φ T) = φ T`. -/
theorem smulLeftCLM_cutoffTempered_of_eqOn_one (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (h : EqOn g 1 (tsupport φ)) :
    TemperedDistribution.smulLeftCLM ℂ g (T.cutoffTempered φ) = T.cutoffTempered φ := by
  ext ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  exact T.cutoffTempered_apply_congr φ fun x hx ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, h hx, Pi.one_apply, one_smul]

end Operations

/-! ### Restrictions of tempered distributions -/

section ToDistribution

/-- The complex-linear extension of the restriction of a tempered distribution `u` to `Ω` is `u`
itself on complex test functions. -/
@[simp]
theorem complexPairing_toDistribution (u : 𝓢'(E, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (TemperedDistribution.toDistribution Ω u).complexPairing φ = u (toSchwartzMapCLM ℝ φ) := by
  rw [complexPairing_apply, TemperedDistribution.toDistribution_apply,
    TemperedDistribution.toDistribution_apply, ← smul_eq_mul,
    ← map_smul, ← map_add]
  congr 1
  ext x
  simpa [postcompCLM_apply, mul_comm] using re_add_im (φ x)

/-- **Cutting off a tempered distribution.** For a tempered distribution `u` restricted to `Ω`
and a test function `φ` on `Ω`, the tempered distribution `φ u` of `Distribution.cutoffTempered`
is the product of `u` with `φ`. -/
@[simp]
theorem cutoffTempered_toDistribution (u : 𝓢'(E, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (TemperedDistribution.toDistribution Ω u).cutoffTempered φ =
      TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) u := by
  ext ψ
  rw [cutoffTempered_def, complexPairing_toDistribution,
    TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)]

/-- **A distribution agrees with its cut-off where the cutoff is one.** If `χ = 1` on an open set
`B ≤ Ω`, then `T` and the tempered distribution `χ T`, restricted to any open set `Ω' ≥ B`, have
the same restriction to `B`. For `Ω' = E` this extends `T` from a neighbourhood of a point to a
distribution on all of `E`. -/
theorem restrictCLM_toDistribution_cutoffTempered (T : 𝓓'(Ω, ℂ)) {χ : 𝓓(Ω, ℂ)}
    {Ω' B : Opens E} (hBΩ : B ≤ Ω) (hBΩ' : B ≤ Ω') (hχ : ∀ x ∈ B, χ x = 1) :
    (restrictCLM (TemperedDistribution.toDistribution Ω' (T.cutoffTempered χ)) : 𝓓'(B, ℂ)) =
      restrictCLM T := by
  ext φ
  rw [restrictCLM_apply, restrictCLM_apply, TemperedDistribution.toDistribution_apply,
    cutoffTempered_apply T χ (χ := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (TestFunction.monoCLM ℝ φ)) fun x ↦ ?_, complexPairing_postcompCLM_ofRealCLM]
  by_cases hx : x ∈ tsupport φ
  · simp [TestFunction.monoCLM_apply, hBΩ, hBΩ', hχ x (φ.tsupport_subset hx)]
  · simp [TestFunction.monoCLM_apply, hBΩ, hBΩ', image_eq_zero_of_notMem_tsupport hx]

end ToDistribution

/-! ### Local properties of cut-off distributions

A property `P` of tempered distributions gives a local property of a distribution `T` on `Ω` at a
point `x`: some neighbourhood `U ⊆ Ω` of `x` has `P (ψ T)` for every test function `ψ` supported
in `U`. Local regularity on a scale of function spaces, such as `Distribution.IsLocallyMemBesovAt`,
is of this form; the lemmas below state its basic properties once, under the closure properties of
`P` that each of them needs. -/

section LocalProperty

variable (P : 𝓢'(E, ℂ) → Prop) {T : 𝓓'(Ω, ℂ)} {x : E}

variable {P}

/-- If the cut-off distributions of `T` near `x` satisfy `P`, so do those of a smooth multiple
`g T`. -/
theorem exists_mem_nhds_forall_cutoffTempered_smulLeftCLM
    (h : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ))
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P ((smulLeftCLM Ω ℂ ⊤ g T).cutoffTempered ψ) :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun ψ hψ ↦ by
    rw [cutoffTempered_smulLeftCLM hg]
    exact hT _ ((TestFunction.tsupport_smulLeftCLM_subset _ ψ).trans
      (inter_subset_right.trans hψ))⟩

/-- **Testing with one cutoff.** If `P` is preserved by multiplication with test functions, the
cut-off distributions of `T` near `x` satisfy `P` exactly when `χ T` does for some test function
`χ` equal to one near `x`. -/
theorem exists_mem_nhds_forall_cutoffTempered_iff_exists_eventually_eq_one
    [FiniteDimensional ℝ E]
    (hP : ∀ u (ψ : 𝓓(Ω, ℂ)), P u → P (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u)) :
    (∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) ↔
      ∃ χ : 𝓓(Ω, ℂ), (∀ᶠ y in 𝓝 x, χ y = 1) ∧ P (T.cutoffTempered χ) := by
  refine ⟨fun ⟨U, hU, hUΩ, hT⟩ ↦ ?_, fun ⟨χ, hχ, hT⟩ ↦ ?_⟩
  · obtain ⟨χ, hχ1, hχU⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
      isCompact_singleton (by rwa [nhdsSet_singleton])
      (singleton_subset_iff.2 (hUΩ (mem_of_mem_nhds hU)))
    exact ⟨χ, by rwa [nhdsSet_singleton] at hχ1, hT χ hχU⟩
  · -- On the set where `χ = 1`, every cut-off distribution `ψ T` is the smooth multiple `ψ (χ T)`.
    have hxΩ : x ∈ Ω := χ.tsupport_subset (subset_tsupport _ (by simp [hχ.self_of_nhds]))
    refine ⟨{y | χ y = 1} ∩ Ω, inter_mem hχ (Ω.isOpen.mem_nhds hxΩ), inter_subset_right,
      fun ψ hψ ↦ ?_⟩
    rw [← smulLeftCLM_cutoffTempered T fun y hy ↦ (hψ hy).1]
    exact hP _ ψ hT

/-- **Testing with one nonvanishing cutoff.** If `P` is preserved by multiplication with test
functions, the cut-off distributions of `T` near `x` satisfy `P` exactly when `χ T` does for some
test function `χ` with `χ x ≠ 0`. -/
theorem exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero
    [FiniteDimensional ℝ E]
    (hP : ∀ u (ψ : 𝓓(Ω, ℂ)), P u → P (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u)) :
    (∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) ↔
      ∃ χ : 𝓓(Ω, ℂ), χ x ≠ 0 ∧ P (T.cutoffTempered χ) := by
  rw [exists_mem_nhds_forall_cutoffTempered_iff_exists_eventually_eq_one hP]
  refine ⟨fun ⟨χ, hχ, hT⟩ ↦ ⟨χ, by simp [hχ.self_of_nhds], hT⟩, fun ⟨χ, hχx, hT⟩ ↦ ?_⟩
  -- A cutoff `ρ` equal to one near `x` is a test-function multiple `h χ`, so `ρ T = h (χ T)`.
  obtain ⟨ρ, h, hρ1, hhχ⟩ := TestFunction.exists_eventually_eq_one_and_mul_eq hχx
  refine ⟨ρ, hρ1, ?_⟩
  rw [← smulLeftCLM_cutoffTempered_of_mul_eq T
    (h.hasCompactSupport.hasTemperateGrowth h.contDiff) hhχ]
  exact hP _ h hT

end LocalProperty

end Distribution

/-! ### Cut-offs of functions -/

open scoped ENNReal

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

variable {f : E → ℂ}

/-- The cut-off `φ T` of the distribution `T` of a locally integrable function `f`, evaluated on a
Schwartz function `ψ`, is the integral of `ψ φ f`. -/
theorem cutoffTempered_ofFun_apply (hf : LocallyIntegrableOn f Ω) (φ : 𝓓(Ω, ℂ)) (ψ : 𝓢(E, ℂ)) :
    (ofFun Ω f volume ⊤).cutoffTempered φ ψ = ∫ x, ψ x * (φ x * f x) := by
  rw [cutoffTempered_def, complexPairing_ofFun hf]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The cut-off `φ T` of the distribution `T` of a locally integrable function `f` is the tempered
distribution of any `Lᵖ` function agreeing almost everywhere with `φ f`. -/
theorem cutoffTempered_ofFun_eq (hf : LocallyIntegrableOn f Ω) (φ : 𝓓(Ω, ℂ))
    {g : Lp ℂ p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ φ x * f x) :
    (ofFun Ω f volume ⊤).cutoffTempered φ = (g : 𝓢'(E, ℂ)) := by
  ext ψ
  rw [cutoffTempered_ofFun_apply hf, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, smul_eq_mul]

/-- An `Lᵖ` function whose tempered distribution is the cut-off `φ T` of the distribution `T` of a
locally integrable function `f` agrees almost everywhere with `φ f`. -/
theorem ae_eq_of_cutoffTempered_ofFun_eq (hf : LocallyIntegrableOn f Ω) (φ : 𝓓(Ω, ℂ))
    {g : Lp ℂ p (volume : Measure E)}
    (hg : (ofFun Ω f volume ⊤).cutoffTempered φ = (g : 𝓢'(E, ℂ))) :
    g =ᵐ[volume] fun x ↦ φ x * f x := by
  have hφf : Integrable (fun x ↦ φ x * f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport φ.continuous.continuousOn φ.hasCompactSupport
      φ.tsupport_subset
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable Fact.out)
    hφf.locallyIntegrable fun χ hχ hχc ↦ ?_
  -- Test both sides against the complexification of `χ`, a Schwartz function.
  have hχ' : ContDiff ℝ ∞ fun x ↦ (χ x : ℂ) := ofRealCLM.contDiff.comp hχ
  have h := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ((hχc.comp_left ofReal_zero).toSchwartzMap hχ')) hg
  simp only [cutoffTempered_ofFun_apply hf, Lp.toTemperedDistribution_apply,
    HasCompactSupport.toSchwartzMap_toFun] at h
  simp only [real_smul]
  exact h.symm

end Distribution
