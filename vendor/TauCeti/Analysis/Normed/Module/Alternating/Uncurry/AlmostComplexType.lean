/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Alternating/Uncurry/AlmostComplexType.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Alternation and the `(p,q)` type of complex-valued forms

Let `J` be a continuous real-linear endomorphism of a real normed space `E` with `J² = -1`. The
exterior derivative of a differential form is the alternation
`ContinuousAlternatingMap.alternatizeUncurryFin` of its derivative. This file shows how the
alternation interacts with the type decomposition of complex-valued forms for `J`.

The derivation `J.alternatingDerivation` of `(k+1)`-forms corresponds under alternation to
`θ ↦ θ ∘ J + J.alternatingDerivation ∘ θ` on families `θ : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F` of
`k`-forms. The main theorem concerns a first-order variation `(η, A)` of a pair `(ω, J)`, where
`ω` has type `(p,q)` and `J² = -1`: the endomorphisms `A v` anticommute with `J`, and `η`
satisfies the derivative of the type equation. The alternation of `η` then has components of the
types `(p+2,q-1)`, `(p+1,q)`, `(p,q+1)` and `(p-1,q+2)` only, and its two outer components,
of types `(p+2,q-1)` and `(p-1,q+2)`, are determined by `ω` and the bilinear map
`N v w = A (J v) w + A v (J w) - A (J w) v - A w (J v)` alone. When `J` does not vary, so that
every `η v` has type `(p,q)`, only the types `(p+1,q)` and `(p,q+1)` remain. They are the
alternations of the parts `½ (η - I • η ∘ J)` and `½ (η + I • η ∘ J)` of `η` which are
complex-linear and conjugate-linear for `J`, respectively. This applies to the derivative of a
family of forms of type `(p,q)`, which consists of forms of type `(p,q)` again
(`ContinuousAlternatingMap.isOfType_fderivWithin`).

On an almost complex manifold this is the pointwise reason why the exterior derivative of a form
of type `(p,q)` has components of these four types only, and `N` is the Nijenhuis tensor.

Alternating the interior products `v ↦ ι_{A v} ω` of a form `ω` gives the derivation of `A` on
`ω`. For `A = id` and `A = J` this yields the Euler identities: the alternation of
`v ↦ ι_v ω ∓ I • ι_{J v} ω` is `2 p • ω`, respectively `2 q • ω`, for `ω` of type `(p,q)`,
without assuming `J² = -1`. When `J² = -1`, the complex-multilinear extension to the
complexification of the underlying
real space is recovered from contractions with `(1,0)`-vectors when `p > 0`, respectively
`(0,1)`-vectors when `q > 0`. The coordinate wedge formulas are the specializations in complex
coordinates.

## Main declarations

* `ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap`: the derivation of
  an endomorphism is a derivative of pullback, hence continuous linear in the endomorphism.
* `ContinuousLinearMap.alternatingDerivation_alternatizeUncurryFin`: alternation intertwines the
  derivations.
* `ContinuousAlternatingMap.IsOfType.typeProjection_alternatizeUncurryFin_eq_zero`: the four
  bidegrees.
* `ContinuousAlternatingMap.IsOfType.typeProjection_alternatizeUncurryFin_eq_inv_eight_smul`: the
  outer bidegrees through `N`.
* `ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_eq_zero_of_forall_isOfType`: the
  two bidegrees for a constant `J`.
* `ContinuousAlternatingMap.isOfType_alternatizeUncurryFin_succ_left`,
  `ContinuousAlternatingMap.isOfType_alternatizeUncurryFin_succ_right`: alternating a family of
  forms of type `(p,q)` which is complex-linear, respectively conjugate-linear, for `J`.
* `ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_succ_left`,
  `ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_succ_right`: the two components
  for a constant `J`.
* `ContinuousAlternatingMap.IsOfType.alternatizeUncurryFin_curryLeft_sub_I_smul_comp`,
  `ContinuousAlternatingMap.IsOfType.alternatizeUncurryFin_curryLeft_add_I_smul_comp`: the Euler
  real-linear alternation identities with coefficients `2p` and `2q`. For `J² = -1`, their
  specializations in complex coordinates are the coordinate wedge–contraction formulas.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
-/

public section

noncomputable section

open Complex Function Polynomial
open ContinuousAlternatingMap (alternatizeUncurryFin alternatizeUncurryFin_apply)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

namespace ContinuousLinearMap

/-- On normed spaces, the derivation induced by `J` is the derivative at the identity, in the
direction `J`, of pullback of alternating maps. -/
theorem alternatingDerivation_eq_fderivCompContinuousLinearMap (J : E →L[ℝ] E)
    (φ : E [⋀^Fin k]→L[ℝ] F) :
    J.alternatingDerivation φ = φ.fderivCompContinuousLinearMap (.id ℝ E) J := by
  ext v
  rw [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg φ (funext fun j ↦ ?_)
  simpa using (Function.apply_update (fun j (L : E →L[ℝ] E) ↦ L (v j))
    (fun _ ↦ ContinuousLinearMap.id ℝ E) i J j).symm

end ContinuousLinearMap

namespace ContinuousAlternatingMap

open ContinuousLinearMap

section Linear

variable {J : E →L[ℝ] E} {p q : ℕ} {η : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F}

end Linear

section Contraction

variable {J : E →L[ℝ] E} {p q : ℕ} {ω : E [⋀^Fin (k + 1)]→L[ℝ] F}

end Contraction

end ContinuousAlternatingMap
