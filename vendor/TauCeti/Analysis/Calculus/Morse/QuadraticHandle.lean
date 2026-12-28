/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/Morse/QuadraticHandle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Milnor's handle in the quadratic model is a product of discs

Near a nondegenerate critical point of index `λ` with critical value `c`, a Morse function has the
form `f = c - ‖u‖² + ‖v‖²`, where `u ∈ Eᵤ` runs over the `λ` negative directions and `v ∈ Eₛ`
over the positive ones. Milnor lowers `f` near the critical point to
`F = f - μ(‖u‖² + 2‖v‖²)`, where `μ` is a nonincreasing cutoff equal to `2ε` near `0` and vanishing
on `[2ε, ∞)`. The modified function has the same upper sublevel `{F ≤ c + ε} = {f ≤ c + ε}` and no
critical points in the band `F⁻¹[c - ε, c + ε]`, so `{f ≤ c + ε}` is diffeomorphic to the sublevel
`{F ≤ c - ε}`. That sublevel is the lower sublevel `{f ≤ c - ε}` together with the *handle*

`H = {-ε ≤ -‖u‖² + ‖v‖², -‖u‖² + ‖v‖² - μ(‖u‖² + 2‖v‖²) ≤ -ε, ‖u‖² + 2‖v‖² ≤ 2ε}`

(`TauCeti.quadraticHandle ε μ`): every point of `{F ≤ c - ε}` above the level `f = c - ε` lies
in it (`TauCeti.mem_quadraticHandle_or_eq_of_le`). It meets the lower sublevel in its *attaching
region* `H ∩ {-‖u‖² + ‖v‖² = -ε}`.

This file identifies the handle with the product `D^λ × D^(m-λ)` of closed unit discs, carrying the
attaching region onto `∂D^λ × D^(m-λ)`. The identification is explicit: `TauCeti.quadraticHandleMap`
rescales the two components,

`(u, v) ↦ ((‖v‖² + ε)^(-1/2) • u, (‖u‖² + μ(‖u‖² + 2‖v‖²) - ε)^(-1/2) • v)`.

So the squared norms of the two components of the image are `s / (t + ε)` and
`t / (s + μ(s + 2t) - ε)`, where `s = ‖u‖²` and `t = ‖v‖²`. On each line `s = σ (t + ε)` of
constant first coordinate `σ ∈ [0, 1]`, the second coordinate increases strictly with `t` from `0`
on the core `v = 0` to `1` on the top `F = c - ε` of the handle, because `μ` is nonincreasing. So
the map is a bijection from the handle onto the product of the closed unit balls
(`TauCeti.bijOn_quadraticHandleMap`), and since the handle is compact in finite dimensions it is
a homeomorphism (`TauCeti.quadraticHandleHomeomorph`). The first component has norm `1` exactly on
the attaching region (`TauCeti.norm_fst_quadraticHandleMap_eq_one_iff`) and the second exactly on
the top of the handle (`TauCeti.norm_snd_quadraticHandleMap_eq_one_iff`); the second vanishes
exactly on the core `v = 0` (`TauCeti.quadraticHandleMap_snd_eq_zero_iff`). The core contains the
cell `{‖u‖² ≤ ε, v = 0}` (`TauCeti.sqrt_smul_mk_zero_mem_quadraticHandle`), which the map rescales
onto `D^λ × {0}` by dividing by `√ε` (`TauCeti.quadraticHandleMap_sqrt_smul_mk_zero`).

The cutoff is assumed continuous, nonincreasing, larger than `ε` at `ε`, and positive exactly on
`(-∞, 2ε)`; the last condition makes the handle end where the cutoff does.

The file also records the one-variable step of Milnor's proof that the lowered model has no
critical points off the core: along the curve scaling `v` by `t`, the lowered function is
`t ↦ C + t²‖v‖² - μ(a + 2t²‖v‖²)`, and for a nonincreasing cutoff `μ` its derivative
`2‖v‖²(1 - 2μ')` at `t = 1` vanishes only if `v = 0`
(`TauCeti.eq_zero_of_hasDerivAt_add_sq_mul_sub_comp`).

## Main declarations

* `TauCeti.quadraticHandle`: Milnor's handle in the quadratic model.
* `TauCeti.quadraticHandleMap`: the rescaling which straightens it.
* `TauCeti.bijOn_quadraticHandleMap`: the rescaling maps the handle bijectively onto the product
  of the closed unit balls.
* `TauCeti.quadraticHandleHomeomorph`: the homeomorphism of the handle with `D^λ × D^(m-λ)`.
* `TauCeti.eq_zero_of_hasDerivAt_add_sq_mul_sub_comp`: the one-variable step of Milnor's
  critical-point argument.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  proof of Theorem 3.2 and Remark 3.3.
-/

public section

open Set Metric

noncomputable section

namespace TauCeti

variable {Eᵤ Eₛ : Type*} [NormedAddCommGroup Eᵤ] [NormedAddCommGroup Eₛ] {ε : ℝ} {μ : ℝ → ℝ}
  {z : Eᵤ × Eₛ}

open Filter Topology in
/-- **The one-variable step of Milnor's argument.** Along the curve scaling the positive
coordinates by `t`, Milnor's function is `t ↦ C + t² b - μ(a + 2t² b)` near `t = 1`. If its
derivative at `1`, which is `2b(1 - 2μ'(a + 2b))`, vanishes for a nonincreasing differentiable
cutoff `μ`, then `b = 0`. -/
theorem eq_zero_of_hasDerivAt_add_sq_mul_sub_comp (hμ : Differentiable ℝ μ)
    (hμa : Antitone μ) {h : ℝ → ℝ} {a b C : ℝ}
    (heq : h =ᶠ[𝓝 1] fun t ↦ C + t ^ 2 * b - μ (a + 2 * (t ^ 2 * b))) (hd : HasDerivAt h 0 1) :
    b = 0 := by
  have hq := (hasDerivAt_pow 2 (1 : ℝ)).mul_const b
  have hg := (hq.const_add C).sub ((hμ _).hasDerivAt.comp 1 ((hq.const_mul 2).const_add a))
  have hval := (hg.congr_of_eventuallyEq heq).unique hd
  have h : b * (2 - 4 * deriv μ (a + 2 * (1 ^ 2 * b))) = 0 := by linear_combination hval
  have := hμa.deriv_nonpos (x := a + 2 * (1 ^ 2 * b))
  exact (mul_eq_zero.1 h).resolve_right (by linarith)

variable [NormedSpace ℝ Eᵤ] [NormedSpace ℝ Eₛ]

/-! ### The handle in the coordinates `s = ‖u‖²`, `t = ‖v‖²`

The handle and the rescaling only depend on `s = ‖u‖²` and `t = ‖v‖²`. In these coordinates the
handle is the region `-ε ≤ -s + t`, `-s + t - μ(s + 2t) ≤ -ε`, `s + 2t ≤ 2ε`, and the squared norms
of the components of the rescaling are `s / (t + ε)` and `t / (s + μ(s + 2t) - ε)`. -/

section Coordinates

variable (hμa : Antitone μ) (hμε : ε < μ ε)
include hμa hμε

end Coordinates

/-! ### The rescaling as a homeomorphism -/

variable (hε : 0 < ε) (hμa : Antitone μ) (hμε : ε < μ ε)
include hε hμa hμε

end TauCeti
