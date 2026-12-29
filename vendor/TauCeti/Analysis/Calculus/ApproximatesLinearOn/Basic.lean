/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ApproximatesLinearOn/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# A priori estimates and straightening for maps approximating linear maps

An estimate controlling a vector by its image under a continuous linear map and an auxiliary
additive map persists under a nonlinear approximation, with a loss proportional to the
approximation constant. `ApproximatesLinearOn.one_sub_mul_norm_sub_le` records this absorption
estimate. Taking the auxiliary map to be a projection onto the kernel gives the nonlinear form
of the Peetre estimate used in local properness arguments.

Mathlib's local surjectivity and injectivity theorems also locate a unique zero of a map
approximating a linear equivalence on a closed ball:
`ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`.

A map on a convex set `S` with a derivative within `S` that stays close to a linear map `A`
admitting a continuous linear left inverse `P` is injective on `S`, and that derivative is
injective at every point of `S`: `P` of the map approximates the identity
(`Convex.injOn_and_injective_of_norm_hasFDerivWithin_sub_le`).

By the mean value inequality, a map on a convex set whose derivative stays within `c` of `L`
approximates `L` with constant `c` (`Convex.approximatesLinearOn_of_nnnorm_fderiv_sub_le`). In
particular, a map on a convex set whose derivative stays within `c < 1` of the identity is
injective there, with invertible differential
(`Convex.injOn_and_isInvertible_of_norm_fderiv_sub_id_le`).

Combining the last two facts, a zero at which a continuous field of operators `D` is invertible
persists: every map whose derivative stays close to `D` on a small ball around `x`, and which
nearly vanishes at `x`, has a unique zero in the ball, with invertible derivative and at distance
linear in its value at `x` (`ContinuousLinearMap.IsInvertible.exists_eq_zero_perturbation`).

Maps approximating a linear equivalence `L` on one ball with one constant below `‖L⁻¹‖⁻¹` have
targets containing one common ball around any point near their values at the centre
(`TauCeti.exists_ball_subset_toOpenPartialHomeomorph_target`).

A map approximating a product `A × B` of continuous linear maps with constant `ε` has error
bounded by `ε (‖x‖ + ‖y‖)` on a difference `(x, y)`
(`ApproximatesLinearOn.norm_sub_sub_prodMap_le`). So its first component is Lipschitz with
constant `‖A‖ + ε` in the first variable and `ε` in the second
(`ApproximatesLinearOn.norm_fst_sub_le`), and its second component is `B` up to an
`ε`-Lipschitz error (`ApproximatesLinearOn.norm_snd_sub_sub_le`).

If the derivative of a function `g` is approximated by a bilinear map `L` on a convex set, a
critical point `y` of `g` in that set has a value within `(‖L‖ + κ) / 2 * ‖y - x‖ ^ 2` of that at
any other point `x` of the set (`ApproximatesLinearOn.norm_sub_le_of_fderiv_eq_zero`).

When `f` approximates a continuous linear map `L` on `s` up to `δ` and `M` is a continuous linear
operator in the opposite direction, the map `h x = x + M (f x - L x)` approximates the identity up
to `δ ‖M‖` (`ApproximatesLinearOn.id_add_comp_sub`). When `δ ‖M‖ < 1`, `h` is bi-Lipschitz on `s`
with a `(1 - δ ‖M‖)⁻¹`-Lipschitz left inverse on `h '' s`
(`ApproximatesLinearOn.exists_lipschitzOnWith_leftInvOn_id_add_comp_sub`), and when `M` is a right
inverse of `L` (`Function.RightInverse.preimage_id_add_comp_sub`,
`Function.RightInverse.image_id_add_comp_sub_inter_preimage`) this left inverse carries the linear
slices `h '' s ∩ L ⁻¹' {y}` onto the fibres `s ∩ f ⁻¹' {y}`
(`ApproximatesLinearOn.exists_lipschitzOnWith_eq_image_inter_preimage`).

A map `Φ` on a product `E × F` which vanishes on the zero section near `(a, 0)` and has, at
`(a, 0)`, a strict derivative injective on the fibre directions `{0} × F`, with `F`
finite-dimensional, grows linearly away from the zero section: near `(a, 0)`, `‖Φ z‖` is at least
a positive multiple of `‖z.2‖` (`HasStrictFDerivAt.exists_mul_norm_snd_le_norm_apply`), since the
map approximates its derivative and the derivative is bounded below on the fibre directions. In
particular `Φ` has no other zeros near `(a, 0)`
(`HasStrictFDerivAt.eventually_apply_eq_zero_iff_snd_eq_zero`). Applied to the derivative of a
function, this says that a critical zero section with nondegenerate normal Hessian is isolated
among critical points, as for a Morse–Bott critical submanifold, and that the differential
grows at least linearly with the distance to it.
-/

public section

open Filter Function Set Topology
open scoped NNReal Pointwise

namespace Function.RightInverse

end Function.RightInverse

namespace ApproximatesLinearOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An a priori estimate for a linear map on `s - s` persists under a nonlinear approximation,
with its left side scaled by `1 - C * ε`. For `C * ε < 1`, this controls `‖x - y‖` by the images
under `f` and an auxiliary additive map `P`.

Taking `P` to be a projection onto the kernel recovers the nonlinear Peetre estimate; see
Wendl, *Fredholm operators*, Lemma 5.2, for the linear estimate. -/
theorem one_sub_mul_norm_sub_le {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {ε : ℝ≥0}
    (hf : ApproximatesLinearOn f f' s ε) {G 𝓕 : Type*} [SeminormedAddGroup G]
    [FunLike 𝓕 E G] [AddMonoidHomClass 𝓕 E G] {P : 𝓕} {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ z ∈ s - s, ‖z‖ ≤ C * ‖f' z‖ + ‖P z‖)
    {x : E} (hx : x ∈ s) {y : E} (hy : y ∈ s) :
    (1 - C * (ε : ℝ)) * ‖x - y‖ ≤ C * ‖f x - f y‖ + ‖P x - P y‖ := by
  have hestxy := hest (x - y) (sub_mem_sub hx hy)
  rw [map_sub P x y] at hestxy
  have hnorm : ‖f' (x - y)‖ ≤ ‖f x - f y‖ + (ε : ℝ) * ‖x - y‖ :=
    (norm_le_norm_add_norm_sub (f x - f y) _).trans (by gcongr; exact hf x hx y hy)
  linarith [mul_le_mul_of_nonneg_left hnorm hC]

/-! ### Maps approximating a product map -/

section ProdMap

variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {f : E₁ × E₂ → F₁ × F₂} {A : E₁ →L[𝕜] F₁}
  {B : E₂ →L[𝕜] F₂} {s : Set (E₁ × E₂)} {ε : ℝ≥0} {p q : E₁ × E₂}

end ProdMap

/-! ### Straightening a map along a continuous linear operator -/

section Straightening

variable {f : E → F} {L : E →L[𝕜] F} {M : F →L[𝕜] E} {s : Set E} {δ : ℝ≥0}

end Straightening

end ApproximatesLinearOn

/-- On a convex set on which every derivative of `f` is within `c` of `L` in norm, the map `f`
approximates `L` with constant `c`. This is the converse of
`ApproximatesLinearOn.norm_sub_le_of_hasFDerivAt`, by the mean value inequality. -/
theorem Convex.approximatesLinearOn_of_nnnorm_fderiv_sub_le {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {L : E →L[𝕜] F}
    {s : Set E} {c : ℝ≥0} (hs : Convex ℝ s) (hd : ∀ x ∈ s, DifferentiableAt 𝕜 f x)
    (hb : ∀ x ∈ s, ‖fderiv 𝕜 f x - L‖₊ ≤ c) :
    ApproximatesLinearOn f L s c :=
  fun _ hx _ hy ↦ hs.norm_image_sub_le_of_norm_fderiv_le' hd (fun z hz ↦ hb z hz) hy hx

namespace ContinuousLinearMap.IsInvertible

open Metric

end ContinuousLinearMap.IsInvertible

namespace TauCeti

open Metric

end TauCeti
