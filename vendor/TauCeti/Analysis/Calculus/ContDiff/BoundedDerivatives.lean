/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/BoundedDerivatives.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Smooth functions with bounded derivatives

The smooth functions with globally bounded derivatives of each order form a vector subspace
`TauCeti.smoothBoundedDerivatives` of `E → F`. Each derivative has its own bound; no common bound
across orders is required. It contains the constant maps
(`TauCeti.const_mem_smoothBoundedDerivatives`) and is closed under derivatives in a fixed direction
(`TauCeti.fderiv_apply_mem_smoothBoundedDerivatives`) and under continuous bilinear maps, by the
Leibniz rule (`ContinuousLinearMap.mem_smoothBoundedDerivatives_of_bilinear`).

On a set `s`, the predicate `TauCeti.BddDerivOn 𝕜 k f s` asks that `f` be `Cᵏ` on `s` with its
derivatives of order at most `k` bounded on `s` by one constant. On an open set it passes to
directional derivatives, one order lower (`TauCeti.BddDerivOn.fderiv_apply`), and to scalar
multiples and finite sums; on any set it survives adding a constant. A function that is `Cᵏ` on a
set of unique differentiability containing the compact closure of an open set `s` has this property
on `s` (`ContDiffOn.bddDerivOn_of_isCompact_closure`), and a compactly supported `Cᵏ` function has
it on every set (`HasCompactSupport.bddDerivOn`).

## Main declarations

* `TauCeti.smoothBoundedDerivatives`: smooth functions with globally bounded derivatives.
* `TauCeti.BddDerivOn`: `Cᵏ` on a set, with derivatives of order at most `k` bounded there.
-/

public section

open scoped ContDiff

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

section Closure

variable {𝕜 E F}

end Closure

/-! ### Derivatives bounded on a set -/

section BddDerivOn

variable {𝕜 E F}
variable {s : Set E} {k l : ℕ} {f : E → F}

variable (𝕜) in
/-- `f` is `Cᵏ` on `s`, and its derivatives of order at most `k` are bounded on `s` by a common
constant. -/
def BddDerivOn (k : ℕ) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn 𝕜 k f s ∧ ∃ C : ℝ, ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C

/-- A function with bounded derivatives up to order `k` on `s` is `Cᵏ` on `s`. -/
theorem BddDerivOn.contDiffOn (h : BddDerivOn 𝕜 k f s) : ContDiffOn 𝕜 k f s :=
  h.1

/-- The derivatives of order at most `k` have a common bound on `s`. -/
theorem BddDerivOn.exists_bound (h : BddDerivOn 𝕜 k f s) :
    ∃ C : ℝ, ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C :=
  h.2

end BddDerivOn

end TauCeti

/-- **Bounded derivatives from compact closure.** If `f` is `Cᵏ` on a set `U` of unique
differentiability containing the compact closure of an open set `s`, then the derivatives of `f`
of order at most `k` are bounded on `s`. -/
theorem ContDiffOn.bddDerivOn_of_isCompact_closure {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {U s : Set E} {k : ℕ} (hf : ContDiffOn 𝕜 k f U) (hU : UniqueDiffOn 𝕜 U)
    (hs : IsOpen s) (hcpt : IsCompact (closure s)) (hsU : closure s ⊆ U) :
    TauCeti.BddDerivOn 𝕜 k f s := by
  -- The derivatives within `U` have a common bound on the compact set `closure s`.
  obtain ⟨A, hA⟩ := hf.exists_bound_iteratedFDerivWithin hU hcpt hsU
  refine ⟨hf.mono (subset_closure.trans hsU), A, fun i hi x hx => ?_⟩
  -- On the open set `s ⊆ U`, the derivative within `U` is the derivative.
  have hxU : U =ᶠ[nhds x] (Set.univ : Set E) :=
    Filter.eventuallyEqSet_univ.2
      (Filter.mem_of_superset (hs.mem_nhds hx) (subset_closure.trans hsU))
  have h := hA i hi x (subset_closure hx)
  rwa [iteratedFDerivWithin_congr_set hxU, iteratedFDerivWithin_univ] at h
