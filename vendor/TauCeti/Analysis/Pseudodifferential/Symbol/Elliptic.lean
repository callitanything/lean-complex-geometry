/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Elliptic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.CutoffInverse
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Elliptic symbols and their inverse symbols

A symbol `a ∈ S^m_{1,0}` with values in `V →L[ℂ] W` is *elliptic above the radius `R`*
(`TauCeti.Symbol.IsEllipticAbove`) if at every frequency `ξ` with `R ≤ ‖ξ‖` the value `a(x, ξ)`
is invertible, with

`‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`

for `x` in each compact set, where `⟨ξ⟩ = (1 + ‖ξ‖²)^(1/2)`. It is *uniformly elliptic above `R`*
(`TauCeti.Symbol.IsUniformlyEllipticAbove`) if one constant `C` works for all positions `x`. In
both notions the radius `R` is the same for all positions.

A symbol elliptic above `|t|` supplies the hypotheses of the cut-off inverse
`TauCeti.Symbol.cutoffInverse χ t (x, ξ) = χ(ξ / t) a(x, ξ)⁻¹`, a symbol of order `-m`
(`TauCeti.Symbol.IsEllipticAbove.exists_norm_inverse_le`). For `t ≠ 0` it equals `a(x, ξ)⁻¹` for
`‖ξ‖ ≥ 2 |t|`, so its pointwise products with `a` in either order are the identity up to a
smoothing symbol (`TauCeti.Symbol.isSmoothing_cutoffInverse_comp_sub` and
`TauCeti.Symbol.isSmoothing_comp_cutoffInverse_sub`), and it does not depend on the cutoff and the
radius modulo smoothing symbols (`TauCeti.Symbol.isSmoothing_cutoffInverse_sub_cutoffInverse`).
This is the first step in the construction of a parametrix of an elliptic pseudodifferential
operator.

Conversely, a symbol that a symbol of order `-m` inverts at all large frequencies is elliptic
(`TauCeti.Symbol.isEllipticAbove_of_comp_eq_id`), so a symbol is elliptic above some radius
exactly when it has such an inverse (`TauCeti.Symbol.exists_isEllipticAbove_iff`), and similarly
for uniform ellipticity (`TauCeti.Symbol.exists_isUniformlyEllipticAbove_iff`). For example the
Bessel weight `⟨ξ / 2π⟩^s` is uniformly elliptic of order `s`
(`TauCeti.Symbol.isUniformlyEllipticAbove_besselPotential`).

## Main declarations

* `TauCeti.Symbol.IsEllipticAbove`, `TauCeti.Symbol.IsUniformlyEllipticAbove`: ellipticity of a
  symbol above a radius, with locally uniform and uniform constants;
  `TauCeti.Symbol.isEllipticAbove_iff_isEllipticOn` identifies the first with ellipticity on the
  set of large frequencies (`TauCeti.Symbol.IsEllipticOn`).
* `TauCeti.Symbol.isSmoothing_cutoffInverse_comp_sub`,
  `TauCeti.Symbol.isSmoothing_comp_cutoffInverse_sub`: the cut-off inverse is a pointwise
  two-sided inverse of `a` modulo smoothing symbols, and
  `TauCeti.Symbol.isSmoothing_cutoffInverse_sub_cutoffInverse`: it does not depend on the cutoff
  and the radius modulo smoothing symbols.
* `TauCeti.Symbol.exists_isEllipticAbove_iff`, `TauCeti.Symbol.exists_isUniformlyEllipticAbove_iff`:
  characterizations of ellipticity by inverse symbols, and
  `TauCeti.Symbol.exists_mem_nhdsSet_isEllipticOn_iff` for ellipticity near a compact set of
  positions only.
* `TauCeti.Symbol.IsEllipticAbove.comp`, `TauCeti.Symbol.IsUniformlyEllipticAbove.comp`: pointwise
  products of elliptic symbols are elliptic.
* `ContinuousLinearMap.IsInvertible.isInvertible_and_norm_inverse_le_of_norm_sub_le_rpow_weight`:
  a perturbation of order `m - 1` of an operator whose inverse is bounded by `C₀ ⟨ξ⟩^(-m)` is
  invertible at large frequencies, with inverse bounded by `2 C₀ ⟨ξ⟩^(-m)`; this passes
  ellipticity from a principal part to the full symbol.
* `TauCeti.Symbol.HasCompactSpatialSupport.isCompact_closure_of_comp_eq_id`: a symbol with
  compact spatial support has a left inverse at large frequencies only at a relatively compact
  set of positions.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

variable {n : ℕ}

namespace Symbol

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' R R' : ℝ}

/-! ### Elliptic symbols -/

/-! ### The inverse symbol -/

section CutoffInverse

variable [CompleteSpace V] (a : Symbol n V W m) (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ}
  (hinv : ∀ x ξ, |t| ≤ ‖ξ‖ → (a.coefficient (x, ξ)).IsInvertible)
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ C, ∀ x ∈ K, ∀ ξ, |t| ≤ ‖ξ‖ →
    ‖(a.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2))

end CutoffInverse

/-! ### Characterizations -/

/-- **Ellipticity near a compact set by inverse symbols.** Let `K` be a compact set of positions.
A symbol `a` of order `m` is elliptic on some neighbourhood of `K`, at the frequencies of norm at
least some radius, exactly when a symbol of order `-m` inverts it at all large frequencies and all
positions near `K`. Nothing is asked of `a` away from `K`. -/
theorem exists_mem_nhdsSet_isEllipticOn_iff [CompleteSpace V] {a : Symbol n V W m}
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    (∃ N ∈ 𝓝ˢ K, ∃ R, a.IsEllipticOn {p | p.1 ∈ N ∧ R ≤ ‖p.2‖}) ↔
      ∃ b : Symbol n W V (-m), ∃ R, ∀ᶠ x in 𝓝ˢ K, ∀ ξ, R ≤ ‖ξ‖ →
        b.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V ∧
          a.coefficient (x, ξ) ∘L b.coefficient (x, ξ) = .id ℂ W := by
  constructor
  · rintro ⟨N, hN, R, ha⟩
    -- A cutoff `ψ` equal to `1` near `K` and vanishing outside `N`, and the symbol
    -- `r(x, ξ) = ψ(x) χ(ξ / t) id` of order `0`, `t = |R| + 1`, which vanishes wherever `a` is not
    -- known to be elliptic. (`χ(ξ / t) id` is `TauCeti.Symbol.dilatedCutoff`, which is defined
    -- downstream of this file; here it is the cut-off inverse of the identity.)
    obtain ⟨ψ, hψ, -, hψ1, -, hψN⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_interior
      (subset_interior_iff_mem_nhdsSet.2 hN)
    set χ : FrequencyCutoff (CoordinateSpace n) := default
    set t := |R| + 1
    have ht : 0 < t := by positivity
    set r := (cutoff V hψ).comp ((const (.id ℂ V)).cutoffInverse χ t
      (fun x ξ _ ↦ by
        rw [coefficient_const]
        exact .of_inverse (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _))
      fun _ _ ↦ ⟨1, fun _ _ _ _ ↦ by simpa using ContinuousLinearMap.norm_id_le⟩)
    have hr (x ξ : CoordinateSpace n) :
        r.coefficient (x, ξ) = (χ (t⁻¹ • ξ) * ψ x) • ContinuousLinearMap.id ℂ V := by
      simp [r, coefficient_comp, mul_smul]
    have hrS : ∀ p ∉ {p : CoordinateSpace n × CoordinateSpace n | p.1 ∈ N ∧ R ≤ ‖p.2‖},
        r.coefficient p = 0 := by
      rintro ⟨x, ξ⟩ hp
      rw [hr]
      by_cases hx : x ∈ N
      · have hξ : ‖ξ‖ ≤ t := by
          have := not_le.1 fun h ↦ hp ⟨hx, h⟩
          linarith [le_abs_self R]
        simp [χ.apply_inv_smul_eq_zero ht hξ]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hψN h))]
    refine ⟨inclusion (by simp) (r.compInverse a hrS ha), 2 * t, ?_⟩
    filter_upwards [eventually_nhdsSet_iff_forall.2 hψ1] with x hx ξ hξ
    have hχ : χ (t⁻¹ • ξ) = 1 := χ.apply_inv_smul_eq_one ht hξ
    have hxN : x ∈ N := interior_subset (hψN (subset_tsupport _ (by simp [hx])))
    have hinv := ha.isInvertible (p := (x, ξ)) ⟨hxN, by linarith [le_abs_self R]⟩
    have hr1 : r.coefficient (x, ξ) = .id ℂ V := by simp [hr, hx, hχ]
    refine ⟨?_, ?_⟩
    · rw [coefficient_inclusion, coefficient_compInverse_comp_coefficient, hr1]
    · rw [coefficient_inclusion, coefficient_compInverse, hr1, ContinuousLinearMap.id_comp]
      exact hinv.self_comp_inverse
  · rintro ⟨b, R, h⟩
    refine ⟨_, h, R, isEllipticOn_iff.2 fun K' hK' ↦ (b.exists_norm_coefficient_le K' hK').imp
      fun C hC ⟨x, ξ⟩ hp hpK ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hp.1 ξ hp.2
    refine ⟨.of_inverse h₂ h₁, ?_⟩
    rw [ContinuousLinearMap.inverse_eq h₂ h₁]
    exact hC x hpK ξ

/-- A symbol with compact spatial support has a left inverse at large frequencies only at a
relatively compact set of positions: if `e(x, ξ) ∘ a(x, ξ) = 1` at all frequencies `‖ξ‖ ≥ R` and
all positions `x ∈ U`, and `V` is nontrivial, then `U` has compact closure. -/
theorem HasCompactSpatialSupport.isCompact_closure_of_comp_eq_id [Nontrivial V]
    {a : Symbol n V W m} {e : Symbol n W V m'} (ha : a.HasCompactSpatialSupport)
    {U : Set (CoordinateSpace n)}
    (he : ∀ x ∈ U, ∀ ξ, R ≤ ‖ξ‖ → e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V) :
    IsCompact (closure U) := by
  obtain ⟨K, hK, haK⟩ := hasCompactSpatialSupport_iff.1 ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact subsingleton_of_subsingleton.isCompact
  -- At a position `x ∉ K`, `a(x, ξ) = 0` cannot have a left inverse.
  refine hK.closure_of_subset fun x hx ↦ by_contra fun hxK ↦ ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := he x hx (max R 0 • EuclideanSpace.single ⟨0, hn⟩ 1) (by
    simp [norm_smul, abs_of_nonneg (le_max_right R 0)])
  rw [haK x hxK, ContinuousLinearMap.comp_zero] at h
  exact hv (by simpa using (congrArg (fun T : V →L[ℂ] V ↦ T v) h).symm)

end Symbol

end TauCeti

namespace ContinuousLinearMap.IsInvertible

open TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- **Perturbation of an inverse bounded by `C₀ ⟨ξ⟩^(-m)`.** If `‖A⁻¹‖ ≤ C₀ ⟨ξ⟩^(-m)` and
`‖B - A‖ ≤ C₁ ⟨ξ⟩^(m - 1)` at a frequency of norm at least `R ≥ 2 C₀ C₁`, `R > 0`, then
`C₀ ⟨ξ⟩^(-m) ‖B - A‖ ≤ 1 / 2`, so `B` is invertible with `‖B⁻¹‖ ≤ 2 C₀ ⟨ξ⟩^(-m)`. -/
theorem isInvertible_and_norm_inverse_le_of_norm_sub_le_rpow_weight [CompleteSpace V]
    {A B : V →L[ℂ] W} (hA : A.IsInvertible) {C₀ C₁ R : ℝ} {ξ : CoordinateSpace n}
    (hR : 0 < R) (hCR : 2 * C₀ * C₁ ≤ R) (hξ : R ≤ ‖ξ‖)
    (hM : ‖A.inverse‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (-m / 2))
    (hBA : ‖B - A‖ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2)) :
    B.IsInvertible ∧ ‖B.inverse‖ ≤ 2 * C₀ * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := by
  set M := C₀ * (1 + ‖ξ‖ ^ 2) ^ (-m / 2)
  have hw₀ := rpow_weight_pos ξ (-m)
  have hw₁ := rpow_weight_pos ξ (m - 1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left hM0 hw₀
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hBA) hw₁
  -- `⟨ξ⟩^(-m) ⟨ξ⟩^(m - 1) = ⟨ξ⟩^(-1) ≤ R⁻¹`.
  have hw : (1 + ‖ξ‖ ^ 2) ^ (-m / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) ≤ R⁻¹ := by
    have h := rpow_weight_le_rpow_mul_rpow_weight (s := -1) (s' := 0) hR hξ (by norm_num)
    rw [← one_add_norm_sq_rpow_add]
    convert h using 2
    · ring
    · simp [Real.rpow_neg_one]
  -- `M ‖B - A‖ ≤ C₀ C₁ ⟨ξ⟩^(-m) ⟨ξ⟩^(m - 1) ≤ C₀ C₁ R⁻¹ ≤ 1 / 2`.
  have hsmall : M * ‖B - A‖ ≤ 1 / 2 := by
    calc M * ‖B - A‖ ≤ M * (C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2)) := by gcongr
      _ = C₀ * C₁ * ((1 + ‖ξ‖ ^ 2) ^ (-m / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2)) := by ring
      _ ≤ C₀ * C₁ * R⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hR]
        linarith
  have hlt : M * ‖B - A‖ < 1 := hsmall.trans_lt (by norm_num)
  refine ⟨hA.of_mul_norm_sub_lt hM hlt,
    (hA.norm_inverse_le_of_mul_norm_sub_lt hM hlt).trans ?_⟩
  rw [div_le_iff₀ (sub_pos.2 hlt), mul_assoc]
  nlinarith

end ContinuousLinearMap.IsInvertible
