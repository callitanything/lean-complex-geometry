/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/Morse/Persistence.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Normed.Operator.CompactFamily
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Persistence of nondegenerate critical points under small `C²` perturbations

A nondegenerate critical point `x` of `f` survives every sufficiently small `C²` perturbation:
on each sufficiently small closed ball around `x` there is a threshold `δ > 0` such that every
function `g` which is `C²` on the ball, whose differential at `x` has norm at most `δ`, and whose
second derivative stays within `δ` of that of `f` on the ball, has exactly one critical point in
the ball. That critical point is nondegenerate, its distance to `x` is linearly controlled by
`‖fderiv ℝ g x‖`, and its critical value differs from `g x` by a quadratic amount in
`‖fderiv ℝ g x‖`. In finite dimensions its Morse index is that of `x`.

Unlike the continuation theorem
`TauCeti.IsNondegenerateCriticalPoint.exists_contDiffAt_criticalPoint_continuation`, no
parametrised family is involved: the perturbation is an arbitrary function, and the size of the
admissible perturbation is uniform on the chosen ball. A perturbation that is `C²`-close to `f`
on the ball satisfies the hypotheses, since the differential of `f` vanishes at `x`.

The existence and uniqueness of the perturbed critical point follow from
`ContinuousLinearMap.IsInvertible.exists_eq_zero_perturbation`, which rests on Mathlib's
quantitative inverse function theorem: on the ball the differential of `g` approximates the
invertible Hessian of `f` at `x`, so it is injective there and its image contains an explicit ball
around `fderiv ℝ g x`. The Morse index is preserved because the negative index of a nondegenerate
symmetric bilinear form is locally constant.

Nondegeneracy of all critical points on a compact set `K` persists as well: there is
`δ > 0` such that every function `g`, `C²` on `K`, whose first and second derivatives stay within
`δ` of those of `f` on `K`, again has only nondegenerate critical points on `K`. At a point of `K`
either the differential of `f` is far from zero, and then so is that of `g`, or the second
derivative of `f` is far from the closed set of non-invertible operators, and then that of `g` is
invertible. Compactness makes the two alternatives uniform.

## Main declarations

* `TauCeti.IsNondegenerateCriticalPoint.exists_criticalPoint_perturbation`: in a Banach space, a
  small perturbation has a unique critical point near `x`; it is nondegenerate, with controlled
  location and critical value.
* `TauCeti.IsNondegenerateCriticalPoint.exists_pos_forall_morseIndex_eq`: in finite dimensions,
  a `C²` function whose Hessian at a point is close to the Hessian of `f` at `x` has the same Morse
  index there.
* `TauCeti.IsNondegenerateCriticalPoint.exists_criticalPoint_perturbation_morseIndex_eq`: in
  finite dimensions the perturbed critical point moreover has the Morse index of `x`.
* `TauCeti.HasNondegenerateCriticalPointsOn.exists_pos_forall_hasNondegenerateCriticalPointsOn`:
  in a Banach space, a function `C²`-close to `f` on a compact set on which `f` has only
  nondegenerate critical points has only nondegenerate critical points there.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §2.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti.IsNondegenerateCriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

end TauCeti.IsNondegenerateCriticalPoint

namespace TauCeti.HasNondegenerateCriticalPointsOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- **Nondegeneracy on a compact set persists under small `C²` perturbations.**

Let `f` have only nondegenerate critical points on a compact subset `K` of a Banach space, with
first and second derivatives continuous on `K`. Then there is `δ > 0` such that every function `g`
which is `C²` at each point of `K`, and whose first and second derivatives are within `δ` of those
of `f` at each point of `K`, again has only nondegenerate critical points on `K`. -/
theorem exists_pos_forall_hasNondegenerateCriticalPointsOn [CompleteSpace E] {K : Set E}
    (hK : IsCompact K) (hf₁ : ContinuousOn (fderiv ℝ f) K)
    (hf₂ : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K) (hM : HasNondegenerateCriticalPointsOn f K) :
    ∃ δ > 0, ∀ g : E → ℝ, (∀ x ∈ K, ContDiffAt ℝ 2 g x) →
      (∀ x ∈ K, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ δ) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ δ) →
      HasNondegenerateCriticalPointsOn g K := by
  -- Apply the compactness lemma to the differential and the Hessian of `f`.
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_isInvertible_of_norm_le hf₁ hf₂
    fun x hx h₀ ↦ (hasNondegenerateCriticalPointsOn_iff.1 hM hx h₀).isInvertible
  exact ⟨δ, hδ, fun g hg hg₁ hg₂ ↦ hasNondegenerateCriticalPointsOn_iff.2 fun x hx hgx ↦
    ⟨hg x hx, hgx, h x hx _ (by simpa [hgx] using hg₁ x hx) (hg₂ x hx)⟩⟩

end TauCeti.HasNondegenerateCriticalPointsOn
