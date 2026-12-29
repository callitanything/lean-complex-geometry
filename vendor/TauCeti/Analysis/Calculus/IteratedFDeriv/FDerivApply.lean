/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedFDeriv/FDerivApply.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Iterated derivatives of a directional derivative

For a sufficiently smooth map `f`, the `i`-th iterated derivative of the directional derivative
`y ↦ Df(y) v` is the derivative of the `i`-th iterated derivative of `f` in the direction `v`:

`Dⁱ (y ↦ Df(y) v) (x) = D(Dⁱ f)(x) v`.

The two sides place the direction `v` in the last and in the first slot of `D^{i+1} f`
respectively, so the identity is a consequence of the symmetry of second derivatives. It is the
form in which a fixed directional derivative commutes with all higher derivatives.

As an application, every derivative of the first-order Taylor remainder
`z ↦ f (z - h) - f z + Df(z) h` of a compactly supported `C^{i+1}` map is `o(‖h‖)` uniformly on the
whole space. This controls every derivative of the difference quotients of translates of a
compactly supported smooth function at once. The same holds for the first-order Taylor remainder
`x ↦ g (p + h, x) - g (p, x) - Dg(p, x) (h, 0)` of a compactly supported map `g` on a product in
its first variable, with derivatives taken in the second: this controls the difference quotients
of a smooth family of compactly supported functions with respect to a parameter.

## Main declarations

* `ContDiff.iteratedFDeriv_fderiv_apply`: `Dⁱ (y ↦ Df(y) v) = D(Dⁱ f)(·) v`.
* `ContDiff.norm_iteratedFDeriv_fderiv_apply_le`: `‖Dⁱ (y ↦ Df(y) v)‖ ≤ ‖D^{i+1} f‖ ‖v‖`.
* `ContDiff.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le`: a bound on the derivatives of `f`
  up to order `k + 1` bounds those of `y ↦ Df(y) v` up to order `k`.
* `ContDiff.exists_bound_iteratedFDeriv_fderiv_apply`: the same with a separate bound for each
  order.
* `ContDiff.norm_iteratedFDeriv_clm_fderiv_apply_le`,
  `ContDiff.norm_iteratedFDeriv_clm_fderiv_comp_apply_le`: bounds on the derivatives of
  `y ↦ A (Df(y) v)` and, by Faà di Bruno's formula, of `x ↦ A (Df(φ x) v)`, from bounds on the
  derivatives of positive order of `f` and `φ`.
* `ContDiff.ofReal_fderiv_apply`, `ContDiff.norm_iteratedFDeriv_ofReal_fderiv_apply_le`: the
  directional derivative `y ↦ DΦ(y) v` of a real function `Φ`, viewed as a complex function, is
  smooth, with derivatives bounded by those of `Φ`.
* `ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc`: the pointwise form
  `Dⁱ (y ↦ Df(y) v) (x) m = D^{i+1} f (x) (m, v)`, with `v` in the last slot.
* `ContDiff.holderWith_iteratedFDeriv_fderiv_apply`: if `D^{k+1} f` is `r`-Hölder with constant
  `H`, then `D^k (y ↦ Df(y) v)` is `r`-Hölder with constant `H ‖v‖`.
* `TauCeti.tsupport_sub_sub_add_fderiv_subset`: the support of the first-order Taylor remainder.
* `HasCompactSupport.exists_norm_iteratedFDeriv_sub_sub_add_fderiv_le`: the uniform estimate on
  the derivatives of the first-order Taylor remainder.
* `HasCompactSupport.exists_norm_iteratedFDeriv_prod_right_sub_sub_le`: the same estimate for the
  Taylor remainder in a parameter.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `i`-th iterated derivative of a directional derivative `y ↦ Df(y) v` is bounded by the
`(i + 1)`-th iterated derivative of `f`: `‖Dⁱ (y ↦ Df(y) v) (x)‖ ≤ ‖D^{i+1} f (x)‖ ‖v‖`. -/
theorem ContDiff.norm_iteratedFDeriv_fderiv_apply_le {n : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff 𝕜 n f) {i : ℕ} (hi : minSmoothness 𝕜 (i + 1) ≤ n) (v x : E) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) x‖ ≤ ‖iteratedFDeriv 𝕜 (i + 1) f x‖ * ‖v‖ :=
  ((hf.of_le (le_minSmoothness.trans hi)).contDiffOn.norm_iteratedFDeriv_fderiv_apply_le
    isOpen_univ v le_rfl (Set.mem_univ x)).trans_eq (mul_comm _ _)

/-- Bounds on the iterated derivatives of `f` up to order `k + 1`, one for each order, give bounds
on those of a directional derivative `y ↦ Df(y) v` up to order `k`. -/
theorem ContDiff.exists_bound_iteratedFDeriv_fderiv_apply {n : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff 𝕜 n f) {k : ℕ} (hk : minSmoothness 𝕜 (k + 1) ≤ n)
    (hbd : ∀ i ≤ k + 1, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) (v : E) :
    ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) x‖ ≤ C := by
  intro i hi
  obtain ⟨C, hC⟩ := hbd (i + 1) (by omega)
  exact ⟨C * ‖v‖, fun x ↦ (hf.norm_iteratedFDeriv_fderiv_apply_le
    ((minSmoothness_monotone (by gcongr)).trans hk) v x).trans (by gcongr; exact hC x)⟩

/-- A uniform bound `L` on the iterated derivatives of `f` of orders `1` to `k + 1` bounds those of
`y ↦ A (Df(y) v)` up to order `k` by `‖A‖ L ‖v‖`, for a continuous linear map `A`. -/
theorem ContDiff.norm_iteratedFDeriv_clm_fderiv_apply_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {n : WithTop ℕ∞} {f : E → F} (hf : ContDiff 𝕜 n f) {k : ℕ}
    (hk : minSmoothness 𝕜 (k + 1) ≤ n) (A : F →L[𝕜] G) {L : ℝ}
    (hL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ L) (v : E) :
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv 𝕜 i (fun y ↦ A (fderiv 𝕜 f y v)) x‖ ≤ ‖A‖ * (L * ‖v‖) := by
  intro i hi x
  have hd : ContDiff 𝕜 k (fun y ↦ fderiv 𝕜 f y v) :=
    (hf.fderiv_right (le_minSmoothness.trans hk)).clm_apply contDiff_const
  refine (A.norm_iteratedFDeriv_comp_left hd.contDiffAt (mod_cast hi)).trans ?_
  gcongr
  exact (hf.norm_iteratedFDeriv_fderiv_apply_le ((minSmoothness_monotone (by gcongr)).trans hk)
    v x).trans (mul_le_mul_of_nonneg_right (hL (i + 1) (by omega) (by omega) x) (norm_nonneg v))

/-- **Faà di Bruno's bound for a directional derivative along a map.** Uniform bounds `K` on the
iterated derivatives of `φ` of orders `1` to `k` and `L` on those of `f` of orders `1` to `k + 1`
bound those of `x ↦ A (Df(φ x) v)` up to order `k` by `k! ‖A‖ L ‖v‖ max(1, K)ᵏ`, for a continuous
linear map `A`. -/
theorem ContDiff.norm_iteratedFDeriv_clm_fderiv_comp_apply_le {D G : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : WithTop ℕ∞} {f : E → F} {φ : D → E} (hf : ContDiff 𝕜 n f) (hφ : ContDiff 𝕜 n φ) {k : ℕ}
    (hk : minSmoothness 𝕜 (k + 1) ≤ n) (A : F →L[𝕜] G) {K L : ℝ}
    (hφK : ∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv 𝕜 i φ x‖ ≤ K)
    (hfL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ L) (v : E) :
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv 𝕜 i (fun x ↦ A (fderiv 𝕜 f (φ x) v)) x‖ ≤
      k.factorial * (‖A‖ * (L * ‖v‖)) * max 1 K ^ k := by
  intro i hi x
  have hk' : (k + 1 : WithTop ℕ∞) ≤ n := le_minSmoothness.trans hk
  have hg : ContDiff 𝕜 k (fun y ↦ A (fderiv 𝕜 f y v)) :=
    A.contDiff.comp ((hf.fderiv_right hk').clm_apply contDiff_const)
  refine (norm_iteratedFDeriv_comp_le (g := fun y ↦ A (fderiv 𝕜 f y v)) hg
    (hφ.of_le (le_trans (by norm_cast; omega) hk')) (mod_cast hi) x
    (fun j hj ↦ hf.norm_iteratedFDeriv_clm_fderiv_apply_le hk A hfL v j (hj.trans hi) (φ x))
    (fun j hj₁ hj₂ ↦ ((hφK j hj₁ (hj₂.trans hi) x).trans (le_max_right 1 K)).trans
      (le_self_pow₀ (le_max_left 1 K) (by omega)))).trans ?_
  have hC : 0 ≤ ‖A‖ * (L * ‖v‖) :=
    (norm_nonneg _).trans (hf.norm_iteratedFDeriv_clm_fderiv_apply_le hk A hfL v 0 (by omega) (φ x))
  gcongr
  exact le_max_left 1 K

section OfReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : WithTop ℕ∞} {Φ : E → ℝ}

end OfReal

namespace TauCeti

end TauCeti
