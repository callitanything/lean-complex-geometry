/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/EllipticRegularity/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Sobolev
public import TauCeti.Analysis.Pseudodifferential.TemperedDistribution
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Besov

/-!
# Interior elliptic regularity

Let `p` be a symbol of order `m` on `ℝⁿ` with values in `V →L[ℂ] W`, elliptic above some radius
(`TauCeti.Symbol.IsEllipticAbove`), and let `b` be a left parametrix symbol of `p`, a symbol of
order `-m` with `1 ∼ ∑ₖ sharpTerm b p k`
(`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`).
The composition symbol `b # a` is only available when the right factor `a` has compact spatial
support, so the parametrix is applied to a localization of `Op(p)`: a symbol `a` with compact
spatial support that agrees with `p` near the support of a compactly supported Schwartz function
`φ`, for instance `ψ(x) p(x, ξ)` for a cutoff `ψ` equal to `1` near `tsupport φ`. The local left
parametrix identity `(φ b) # a = φ + r` with `r` smoothing
(`TauCeti.Symbol.isSmoothing_sharp_sub_ofSpatial`) gives `Op(φ b) Op(a) = φ + Op(r)` on
the Bessel-potential spaces `H^s = H^{s,2}(ℝⁿ; V)`. This file proves this operator identity and
the regularity of solutions of elliptic equations:

* `TauCeti.Symbol.IsEllipticAbove.exists_isSmoothing_sharp_sub_ofSpatial` is the symbol identity:
  a symbol `q` of order `-m` with compact spatial support, vanishing at positions outside
  `tsupport φ`, such that `q # a - φ` is smoothing, again with compact spatial support.
* `Symbol.IsAsymptoticSum.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_add`
  is the operator identity for a target symbol: if `c ∼ ∑ₖ sharpTerm b p k` for a symbol `c` of
  order `0`, then `Op(φ b) Op(a) u = Op(φ c) u + Op(r) u` with `r` smoothing.
* `TauCeti.Symbol.IsEllipticAbove.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_smulLeftCLM_add`
  is the operator identity: for an elliptic `p`, there are a symbol `q` of order `-m`, vanishing
  at positions outside `tsupport φ`, and a smoothing symbol `r`, both with compact spatial
  support, with `Op(q) Op(a) u = φ u + Op(r) u` for every `u ∈ H^s` and every real `s`.
* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_eventually_comp_eq_id`: **interior elliptic
  regularity** for symbols `a` that are only elliptic near `tsupport φ`, in the sense that a symbol
  `e` of order `-m` is a left inverse of `a(x, ξ)` at all large frequencies and all positions near
  `tsupport φ`. If `u ∈ H^t` and `χ Op(a) u ∈ H^{s - m}` for a function `χ` of temperate growth
  equal to `1` near `tsupport φ`, then `φ u ∈ H^s`, whatever the real numbers `s` and `t`. Unlike
  the interior estimate, this does not assume that `u` already lies in `H^s`, and it only uses
  `Op(a) u` near `tsupport φ`: this is the Euclidean form of `Pu ∈ H^{s - m}_loc ⇒ u ∈ H^s_loc`.
  `TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM` is the case of a symbol `a` that agrees
  near `tsupport φ` with an elliptic `p`; for `χ = 1` its hypothesis is `Op(a) u ∈ H^{s - m}`.
* `TauCeti.Symbol.exists_contDiff_smulLeftCLM_of_eventually_comp_eq_id` and
  `TauCeti.Symbol.IsEllipticAbove.exists_contDiff_smulLeftCLM`: **hypoellipticity**. If `u ∈ H^t`
  and `χ Op(a) u` lies in every `H^σ`, for instance if `Op(a) u = 0`, then `φ u` is a smooth
  function. By the Sobolev embedding `H^s ⊆ C^k` for `s > k + n / 2`
  (`TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev`), this follows from
  regularity at every order `s`. Since `t` may be negative, this applies to distributions that are
  not functions.

The same holds for scalar symbols acting on arbitrary tempered distributions, with no a priori
Sobolev regularity, since the smoothing remainder `Op(r)` maps every tempered distribution into
every `H^s` (`TauCeti.Symbol.IsSmoothing.memSobolev_quantizeTempered`):

* `TauCeti.Symbol.IsEllipticAbove.exists_isSmoothing_and_quantizeTempered_eq_smulLeftCLM_add`:
  the operator identity `Op(q) Op(a) T = φ T + Op(r) T` for every tempered distribution `T`.
* `TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered`: if `T`
  is a tempered distribution with `Op(a) T ∈ H^{s - m}`, then `φ T ∈ H^s`.
* `TauCeti.Symbol.IsEllipticAbove.exists_contDiff_smulLeftCLM_eq_integral_of_forall_memSobolev`:
  **hypoellipticity**. If `Op(a) T` lies in every `H^s`, for instance `Op(a) T = 0`, then `φ T`
  is a smooth function.

The corresponding interior estimate
`‖φ u‖_{H^s} ≤ C (‖Op(a) u‖_{H^{s - m}} + ‖u‖_{H^r})` is
`TauCeti.Symbol.IsEllipticAbove.exists_norm_smulLeftCLM_le`.

## Proof outline

Write `(φ b) # a = φ (b # a)` (`TauCeti.Symbol.coefficient_sharp_of_coefficient_eq_smul`) and
expand `b # a = ∑_{k < N} sharpTerm b a k + R_N` with `R_N` of order `-N`. At a position `x` near
`tsupport φ` the terms `sharpTerm b a k` only involve the derivatives of `a` at `x`, which are
those of `p` (`TauCeti.Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq`), while
`1 - ∑_{k < N} sharpTerm b p k` has order `-N` since `b` is a left parametrix symbol. Hence
`φ ((b # a) - 1)` is `φ` times a symbol of order `-N` at every position, for every `N`. On
Bessel-potential spaces, the composition theorem `TauCeti.Symbol.toDistr_quantizeSobolev_sharp`
turns this into the operator identity.

Regularity uses instead the local parametrix `q = φ e` of a symbol `a` with a left inverse `e` near
`tsupport φ`: `φ u = Op(q) (Op(a) u) - Op(sm) u - Op(rem) u` with `sm` smoothing and `rem` of
order `-1` vanishing outside `tsupport φ`
(`TauCeti.Symbol.exists_isSmoothing_toDistr_smulLeftCLM_eq_quantizeSobolev_sub_sub`). Replace `χ`
by a compactly supported cutoff `χ'` equal to `1` near `tsupport φ` with `χ' = χ' χ`, so that
`χ' Op(a) u ∈ H^{s - m}`. By locality modulo smoothing operators
(`Symbol.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add`),
`Op(q) (Op(a) u)` is `Op(q) (χ' Op(a) u) ∈ H^s` up to a smoothing term, and `Op(rem) u` is
`Op(rem) (ψ u)` up to a smoothing term, for a cutoff `ψ` equal to `1` near `tsupport φ`; the
latter gains one derivative on `ψ u`. Hence, for cutoffs `ψ` and `φ` supported where `e` inverts
`a` and `χ' = 1`, if `ψ u ∈ H^σ` for every such `ψ`, then `φ u ∈ H^{min s (σ + 1)}` for every such
`φ`, and `⌈s - t⌉` steps starting from `u ∈ H^t` reach `H^s`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.6)–(4.11).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open scoped SchwartzMap BesselPotentialSpace ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m R : ℝ}
  {p a : Symbol n V W m}

/-! ### Interior regularity -/

/-- Interior regularity, by induction on the number `k` of derivatives recovered: if `e` is a left
inverse of `a` at large frequencies on the open set `U`, on which `χ = 1`, and
`χ Op(a) u ∈ H^{s - m}` for `u ∈ H^t`, then `φ u ∈ H^{min s (t + k)}` for every compactly
supported Schwartz function `φ` with `tsupport φ ⊆ U`. -/
private theorem memSobolev_smulLeftCLM_min {e : Symbol n W V (-m)}
    (ha : a.HasCompactSpatialSupport) {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    (he : ∀ x ∈ U, ∀ ξ, R ≤ ‖ξ‖ → e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport χ) (hχU : ∀ x ∈ U, χ x = 1)
    {s t : ℝ} {u : H^{t}(CoordinateSpace n, V)}
    (hu : (BesselPotentialSpace.smulLeftCLM (t - m) χ
      (a.quantizeSobolev ha t u)).toDistr.MemSobolev (s - m) 2)
    (k : ℕ) : ∀ {φ : 𝓢(CoordinateSpace n, ℂ)}, HasCompactSupport φ → tsupport φ ⊆ U →
      (BesselPotentialSpace.smulLeftCLM t φ u).toDistr.MemSobolev (min s (t + k)) 2 := by
  induction k with
  | zero =>
    intro φ _ _
    exact (BesselPotentialSpace.memSobolev_toDistr _).mono (by simp)
  | succ k ih =>
    intro φ hφ hφU
    obtain ⟨ψ, hψ, hψU, hψφ⟩ := hφ.isCompact.exists_schwartzMap_cutoff hU hφU
    obtain ⟨q, hq, sm, hsmK, rem, hremK, hsm, hq0, hrem0, hid⟩ :=
      exists_isSmoothing_toDistr_smulLeftCLM_eq_quantizeSobolev_sub_sub ha he hφU
    have hχφ : ∀ᶠ x in 𝓝ˢ (tsupport φ), χ x = 1 :=
      Filter.eventually_of_mem (hU.mem_nhdsSet.2 hφU) hχU
    -- `Op(q) (Op(a) u)` only depends on `χ Op(a) u ∈ H^{s - m}`, up to a smoothing operator.
    obtain ⟨r₁, hr₁, hr₁S, hloc₁⟩ :=
      exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add hq hq0 hχ
        hχφ
    have h₁ : (q.quantizeSobolev hq (t - m) (a.quantizeSobolev ha t u)).toDistr.MemSobolev
        (min s (t + (k + 1 : ℕ))) 2 := by
      rw [hloc₁ (t - m) (a.quantizeSobolev ha t u)]
      refine TemperedDistribution.MemSobolev.add
        ((memSobolev_toDistr_quantizeSobolev hq hu).mono ?_)
        (hr₁S.memSobolev_toDistr_quantizeSobolev hr₁ _ _ _)
      linarith [min_le_left s (t + (k + 1 : ℕ))]
    -- `Op(rem) u` only depends on `ψ u`, which lies in `H^{min s (t + k)}` by induction, up to a
    -- smoothing operator, and `rem` has order `-1`.
    obtain ⟨r₂, hr₂, hr₂S, hloc₂⟩ :=
      exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add hremK
        hrem0 hψ hψφ
    have h₂ : (rem.quantizeSobolev hremK t u).toDistr.MemSobolev (min s (t + (k + 1 : ℕ))) 2 := by
      rw [hloc₂ t u]
      refine TemperedDistribution.MemSobolev.add
        ((memSobolev_toDistr_quantizeSobolev hremK (ih hψ hψU)).mono ?_)
        (hr₂S.memSobolev_toDistr_quantizeSobolev hr₂ _ _ _)
      have hmin : min s (t + (k + 1 : ℕ)) ≤ min s (t + k) + 1 := by
        rw [← min_add_add_right]
        push_cast
        exact min_le_min (by linarith) (by linarith)
      push_cast at hmin ⊢
      linarith
    rw [hid t u]
    exact (h₁.sub (hsm.memSobolev_toDistr_quantizeSobolev hsmK _ _ _)).sub h₂

/-- **Interior elliptic regularity for locally elliptic symbols.** Let `a` be a symbol of order `m`
with compact spatial support and `φ` a Schwartz function, and suppose that a symbol `e` of order
`-m` is a left inverse of `a(x, ξ)` at all frequencies `‖ξ‖ ≥ R` and all positions `x` near
`tsupport φ` (unless `V` is trivial, this forces `φ` to have compact support). Let `χ` be a
function of temperate growth equal to `1` near `tsupport φ`, for instance `χ = 1`. If `u ∈ H^t` and
`χ Op(a) u ∈ H^{s - m}`, then `φ u ∈ H^s`, for all real `s` and `t`. -/
theorem memSobolev_smulLeftCLM_of_eventually_comp_eq_id {e : Symbol n W V (-m)}
    (ha : a.HasCompactSpatialSupport) {φ : 𝓢(CoordinateSpace n, ℂ)}
    (he : ∀ᶠ x in 𝓝ˢ (tsupport φ), ∀ ξ, R ≤ ‖ξ‖ →
      e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {χ : CoordinateSpace n → ℂ} (hχ : χ.HasTemperateGrowth)
    (hχφ : ∀ᶠ x in 𝓝ˢ (tsupport φ), χ x = 1) {s t : ℝ} {u : H^{t}(CoordinateSpace n, V)}
    (hu : (TemperedDistribution.smulLeftCLM W χ (a.quantizeSobolev ha t u).toDistr).MemSobolev
      (s - m) 2) :
    (BesselPotentialSpace.smulLeftCLM t φ u).toDistr.MemSobolev s 2 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have h0 : (BesselPotentialSpace.smulLeftCLM t φ u).toDistr =
        (0 : H^{s}(CoordinateSpace n, V)).toDistr := by
      ext ψ
      exact Subsingleton.elim _ _
    rw [h0]
    exact BesselPotentialSpace.memSobolev_toDistr _
  obtain ⟨U, hU, hφU, hUe⟩ := eventually_nhdsSet_iff_exists.1 (he.and hχφ)
  -- For nontrivial `V`, `a` is only invertible at positions in a compact set.
  have hφ : HasCompactSupport φ :=
    (ha.isCompact_closure_of_comp_eq_id fun x hx ↦ (hUe x hx).1).of_isClosed_subset
      (isClosed_tsupport φ) (hφU.trans subset_closure)
  -- Replace `χ` by a compactly supported cutoff `χ'` with `χ' = χ' χ`.
  obtain ⟨χ', hχ', hχ'U, hχ'φ⟩ := hφ.isCompact.exists_schwartzMap_cutoff hU hφU
  obtain ⟨U', hU', hφU', hU'χ'⟩ := eventually_nhdsSet_iff_exists.1 hχ'φ
  have hχχ' : χ * χ' = χ' := funext fun x ↦ by
    by_cases hx : x ∈ tsupport χ'
    · simp [(hUe x (hχ'U hx)).2]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hu' : (BesselPotentialSpace.smulLeftCLM (t - m) χ'
      (a.quantizeSobolev ha t u)).toDistr.MemSobolev (s - m) 2 := by
    have h := hu.smulLeftCLM χ'
    rwa [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hχ χ'.hasTemperateGrowth, hχχ',
      ← BesselPotentialSpace.toDistr_smulLeftCLM] at h
  have h := memSobolev_smulLeftCLM_min ha (hU.inter hU') (fun x hx ↦ (hUe x hx.1).1) hχ'
    (fun x hx ↦ hU'χ' x hx.2) hu' ⌈s - t⌉₊ hφ (Set.subset_inter hφU hφU')
  rwa [min_eq_left (by linarith [Nat.le_ceil (s - t)])] at h

/-! ### Tempered distributions -/

section Tempered

variable {p a : Symbol n ℂ ℂ m}

end Tempered

end Symbol

end TauCeti
