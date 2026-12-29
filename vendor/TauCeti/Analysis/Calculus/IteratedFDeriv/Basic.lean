/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedFDeriv/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Iterated derivatives of iterated derivatives

The `i`-th iterated derivative of the `m`-th iterated derivative of a function has the same norm
as its `(i + m)`-th iterated derivative. This extends Mathlib's `norm_iteratedFDeriv_fderiv`, the
case `m = 1`, and lets bounds on all iterated derivatives of a function transfer to its iterated
derivative fields. The first iterated derivative, uncurried, is the Fréchet derivative
(`TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one`, with the function-level form
`TauCeti.fderiv_eq_continuousMultilinearCurryFin1_comp`), the `(n + 1)`-st iterated derivative
is the `n`-th iterated derivative of the Fréchet derivative, curried on the right
(`TauCeti.iteratedFDeriv_succ_eq_comp_right'`), while evaluating the third iterated
derivative on three directions gives the three-times curried Fréchet derivative
(`TauCeti.iteratedFDeriv_three_apply`). Differentiating an iterated derivative evaluated on fixed
directions gives the next iterated derivative (`TauCeti.fderiv_iteratedFDeriv_apply`); such an
evaluated iterated derivative is continuous for a `C^n` map
(`ContDiff.continuous_iteratedFDeriv_apply`) and compactly supported for a compactly supported map
(`HasCompactSupport.iteratedFDeriv_apply`). The file also supplies the
two-variable currying isometry used to identify continuous multilinear second derivatives with
curried bilinear maps, with the left currying of the one- and two-variable inverse curryings
(`TauCeti.curryLeft_continuousMultilinearCurryFin1_symm`,
`TauCeti.curryLeft_continuousMultilinearCurryFin2_symm`), and the corresponding exact comparisons
of norms (`TauCeti.norm_fderiv_fderiv`) and of differences of second derivatives, the latter of
which transfers Hölder bounds between the two forms of the
second derivative (`TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two`). The same holds
for the second iterated derivative of the `k`-th iterated derivative and the `(k + 2)`-th iterated
derivative (`TauCeti.holderOnWith_iteratedFDeriv_two_iteratedFDeriv_iff`).
Where a function `ζ` equals one on a neighbourhood of a point, every iterated derivative of
`ζ * u` there is that of `u` (`Filter.EventuallyEq.iteratedFDeriv_mul_eq`), so Hölder bounds for
the iterated derivatives of `ζ * u` pass to `u` where `ζ` is one nearby
(`TauCeti.holderOnWith_iteratedFDeriv_inter_of_mul_of_subset_interior`), and at a point of
which `s` is a neighbourhood every iterated derivative of `s.indicator g` is that of `g`
(`TauCeti.iteratedFDeriv_indicator_of_mem_nhds`). If a translate `g (· + c)` agrees near `x`
with `T ∘ f` for a continuous linear equivalence `T`, the iterated derivatives of `g` at `x + c`
are those of `f` at `x` followed by `T`, without differentiability assumptions
(`ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually`). Hölder bounds for iterated
derivatives agree for maps equal on an open set (`HolderOnWith.iteratedFDeriv_congr_of_isOpen`).
Bounded derivatives up to a finite order have a common bound
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_exists`, and for derivatives of positive
order `TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_one_le`), and such a
common bound is nonnegative and bounds the function itself
(`TauCeti.nonneg_and_norm_le_of_norm_iteratedFDeriv_le`). At a point where a function has norm
at most `C` and its derivatives of orders `1` to `n` are at most `B`, all its derivatives of order
at most `n` are at most `max B C` (`TauCeti.norm_iteratedFDeriv_le_max_of_norm_le`).
Adding a constant to a function does not
change its iterated derivatives of positive order (`TauCeti.iteratedFDeriv_succ_add_const`), nor,
at any order, the distance between the iterated derivatives of two functions shifted by the same
constant (`TauCeti.dist_iteratedFDeriv_add_const`). The iterated derivatives of a scalar multiple
are the scalar multiples of the iterated derivatives, without differentiability assumptions
(`TauCeti.iteratedFDeriv_fun_const_smul_apply`). The
iterated derivatives of a constant `c` have norm at most `‖c‖`
(`TauCeti.norm_iteratedFDeriv_const_le`), and those of positive order of the identity have norm at
most one (`TauCeti.norm_iteratedFDeriv_id_le_one`), as have those of right translations
(`TauCeti.norm_iteratedFDeriv_addRight_le`). The iterated derivatives of positive order of
a continuous linear map `L` are constant (`ContinuousLinearMap.iteratedFDeriv_succ_eq`), so
adding `L` to a differentiable function adds them to its derivatives of positive order
(`ContinuousLinearMap.iteratedFDeriv_succ_add_apply`) and does not change their Hölder constants
(`ContinuousLinearMap.holderOnWith_iteratedFDeriv_succ_add_left_iff`). For `f` of class `C^n` and
`m < n`, the derivative of `D^m f` is `D^(m + 1) f`, curried on the left
(`ContDiff.hasFDerivAt_iteratedFDeriv`). The derivative of
`(D^j g) ∘ f` is the bilinear expression `(D^{j+1} g ∘ f) ∘ Df`
(`TauCeti.fderiv_iteratedFDeriv_comp`), and the derivatives of `(D^0 g) ∘ f` have the same norms as
those of `g ∘ f` (`TauCeti.norm_iteratedFDeriv_iteratedFDeriv_zero_comp`). Along a filter, the
zeroth derivative of `f` is `O(ρ)` exactly when `f` is
(`TauCeti.isBigO_iteratedFDeriv_zero_iff`), and where `Df` agrees locally with a map `g` whose
`n`-th derivative is `O(ρ)`, the `(n + 1)`-th derivative of `f` is `O(ρ)`
(`TauCeti.isBigO_iteratedFDeriv_succ_of_eventuallyEq`); for power bounds the order goes up by one
(`TauCeti.isBigO_iteratedFDeriv_succ_rpow_of_eventuallyEq`).
Derivatives within `s ∩ u`, for an open set `u` on which `s` agrees with a subset `t`, are
derivatives within `t` at points of `u` (`TauCeti.iteratedFDerivWithin_inter_open_of_subset`).
-/

public section

open scoped NNReal Topology

namespace TauCeti

section CurryFin2

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end CurryFin2

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Where the `n`-th iterated derivative of `f` is differentiable, the derivative in the direction
`v` of that iterated derivative evaluated on fixed directions `m` is the next iterated derivative
evaluated on `v` followed by `m`. -/
theorem fderiv_iteratedFDeriv_apply {f : E → F} {n : ℕ} {x : E}
    (hf : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 n f) x) (m : Fin n → E) (v : E) :
    fderiv 𝕜 (fun y ↦ iteratedFDeriv 𝕜 n f y m) x v =
      iteratedFDeriv 𝕜 (n + 1) f x (Fin.cons v m) := by
  rw [fderiv_continuousMultilinear_apply_const_apply hf, iteratedFDeriv_succ_apply_left]
  simp

/-- Bounded derivatives up to order `N` have a common bound. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_forall_exists {f : E → F} {N : ℕ}
    (hbd : ∀ n ≤ N, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∃ G, ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ G := by
  choose C hC using fun n ↦ (em (n ≤ N)).elim (fun hn ↦ (hbd n hn).imp fun _ h _ ↦ h)
    fun hn ↦ ⟨0, fun h ↦ absurd h hn⟩
  exact ⟨∑ n ∈ Finset.range (N + 1), max (C n) 0, fun n hn x ↦ (hC n hn x).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun n ↦ max (C n) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))))⟩

/-- Bounded derivatives of orders `1` to `N + 1` have a common bound. These are the derivatives of
order at most `N` of `Df`. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_forall_one_le {f : E → F} {N : ℕ}
    (hbd : ∀ n, 1 ≤ n → n ≤ N + 1 → ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∃ L, ∀ n, 1 ≤ n → n ≤ N + 1 → ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ L := by
  obtain ⟨L, hL⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_exists (𝕜 := 𝕜)
    (f := fderiv 𝕜 f) (N := N) fun n hn ↦ by
      simpa only [norm_iteratedFDeriv_fderiv] using hbd (n + 1) (by omega) (by omega)
  refine ⟨L, fun n h₁ h₂ x ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  simpa only [norm_iteratedFDeriv_fderiv] using hL n (by omega) x

end TauCeti
