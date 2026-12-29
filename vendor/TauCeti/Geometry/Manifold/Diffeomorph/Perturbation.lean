/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Diffeomorph/Perturbation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz-small perturbations of the identity are diffeomorphisms

If `u : E → E` is `K`-Lipschitz with `K < 1`, on a Banach space `E` over a nontrivially normed
field, then `x ↦ x + u x` is a homeomorphism of `E` (`LipschitzWith.idAddHomeomorph`), because it
approximates the identity (`ApproximatesLinearOn.toHomeomorph`); its inverse is
`(1 - K)⁻¹`-Lipschitz. Its derivative `1 + Du` is invertible everywhere
(`LipschitzWith.idAddFDerivEquiv`), so when `u` is also `C^n`, `1 ≤ n`, the inverse is `C^n`
(`Homeomorph.contDiff_symm`) and `x ↦ x + u x` is a `C^n` diffeomorphism of `E`
(`LipschitzWith.idAddDiffeomorph`).

Cutting off a translation in this way gives the standard local motions of a finite-dimensional
real normed space `E`: for a ball `B(c, r)`, the maps `p ↦ p + ρ(p) • d`, with `ρ` a bump function
supported in `B(c, r)` and equal to `1` near `c`, are `C^n` diffeomorphisms of `E` for `d` small,
fix every point outside `B(c, r)` and carry `c` to `c + d`. After a further cut-off in `d`, they
form a family of diffeomorphisms indexed by all of `E`, depending jointly smoothly on `d` and the
point (`TauCeti.exists_diffeomorph_family_apply_eq_add`). Read in a chart, these are the local
motions that move a point of a manifold continuously to every nearby point.

## Main results

* `LipschitzWith.idAddHomeomorph`, `LipschitzWith.idAddDiffeomorph`: a map `u` which is
  `K`-Lipschitz with `K < 1` makes `x ↦ x + u x` a homeomorphism, and a `C^n` diffeomorphism when
  `u` is `C^n`; `LipschitzWith.hasFDerivAt_idAddHomeomorph_symm` gives the derivative of the
  inverse.
* `LipschitzWith.continuous_idAddHomeomorph_symm`: for a jointly continuous family `v p` of
  `K`-Lipschitz maps, `K < 1`, the inverses of `x ↦ x + v p x` depend jointly continuously on
  `(p, y)`.
* `LipschitzWith.idAddSmulHomeomorph`, `LipschitzWith.continuous_idAddSmulHomeomorph_symm`,
  `LipschitzWith.contDiffAt_idAddSmulHomeomorph_symm`: for scalars `‖w p‖ ≤ 1` depending on a
  parameter `p`, the homeomorphisms `x ↦ x + w p • u x`, whose inverses depend jointly continuously
  on `(p, y)`, and jointly `C^n` where `w` is `C^n` and `u` is `C^n` on an open set, by the
  parametric inverse function theorem `ContDiffOn.parametric_invFunOn`.
* `ContDiff.exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le`: a uniformly small derivative
  error supplies a global diffeomorphism over a real-like scalar field.
* `TauCeti.exists_diffeomorph_family_apply_eq_add`: a jointly smooth family of diffeomorphisms of
  `E` supported in a ball `B(c, r)` and carrying `c` to `c + d` for every small `d`.
-/

public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff NNReal

namespace LipschitzWith

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {u : E → E} {K : ℝ≥0}

omit [CompleteSpace E] in
variable {𝕜} in
/-- `x ↦ x + u x` approximates the identity with the Lipschitz constant of `u`. -/
theorem approximatesLinearOn_id_add (hlip : LipschitzWith K u) :
    ApproximatesLinearOn (fun x ↦ x + u x)
      ((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) univ K := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  convert hlip.lipschitzOnWith (s := univ) using 1
  ext x
  simp

/-- **A Lipschitz-small perturbation of the identity is a homeomorphism.** If `u : E → E` is
`K`-Lipschitz with `K < 1` on a Banach space `E`, then `x ↦ x + u x` is a homeomorphism of `E`.
The field `𝕜` only enters the proof, through Mathlib's `ApproximatesLinearOn.toHomeomorph`. -/
def idAddHomeomorph (hlip : LipschitzWith K u) (hK : K < 1) : E ≃ₜ E :=
  (approximatesLinearOn_id_add (𝕜 := 𝕜) hlip).toHomeomorph _ (by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      simpa using hK)

/-- The derivative `1 + Du a` of `x ↦ x + u x` at `a`, as a continuous linear equivalence: it is
`1 - (-Du a)` with `‖Du a‖ ≤ K < 1`. -/
def idAddFDerivEquiv (hlip : LipschitzWith K u) (hK : K < 1) (a : E) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.unitsEquiv 𝕜 E (Units.oneSub (-fderiv 𝕜 u a) (by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz 𝕜 hlip).trans_lt (by exact_mod_cast hK)))

theorem coe_idAddFDerivEquiv (hlip : LipschitzWith K u) (hK : K < 1) (a : E) :
    (hlip.idAddFDerivEquiv 𝕜 hK a : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + fderiv 𝕜 u a := by
  ext v
  simp [idAddFDerivEquiv, Units.oneSub, sub_eq_add_neg]

variable {𝕜}

/-- The derivative of `x ↦ x + u x` at a point where `u` is differentiable is
`idAddFDerivEquiv`. -/
theorem hasFDerivAt_id_add (hlip : LipschitzWith K u) (hK : K < 1) {a : E}
    (hu : DifferentiableAt 𝕜 u a) :
    HasFDerivAt (fun x ↦ x + u x) (hlip.idAddFDerivEquiv 𝕜 hK a : E →L[𝕜] E) a := by
  rw [coe_idAddFDerivEquiv]
  exact (hasFDerivAt_id a).add hu.hasFDerivAt

/-- The inverse of `x ↦ x + u x` is `C^n` when `u` is `C^n`, `1 ≤ n`. -/
theorem contDiff_idAddHomeomorph_symm {n : WithTop ℕ∞}
    (hlip : LipschitzWith K u) (hK : K < 1) (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) :
    ContDiff 𝕜 n (hlip.idAddHomeomorph 𝕜 hK).symm :=
  (hlip.idAddHomeomorph 𝕜 hK).contDiff_symm
    (fun a ↦ hlip.hasFDerivAt_id_add hK (hu.differentiable (zero_lt_one.trans_le hn).ne' a))
    (contDiff_id.add hu)

/-- **A Lipschitz-small perturbation of the identity is a diffeomorphism.** If `u : E → E` is
`C^n`, `1 ≤ n`, and `K`-Lipschitz with `K < 1`, on a Banach space `E`, then `x ↦ x + u x` is a
`C^n` diffeomorphism of `E`. -/
def idAddDiffeomorph {n : WithTop ℕ∞} (hlip : LipschitzWith K u) (hK : K < 1)
    (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E where
  toEquiv := (hlip.idAddHomeomorph 𝕜 hK).toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_id.add hu)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (hlip.contDiff_idAddHomeomorph_symm hK hu hn)

@[simp]
theorem coe_idAddDiffeomorph {n : WithTop ℕ∞} (hlip : LipschitzWith K u)
    (hK : K < 1) (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) :
    ⇑(hlip.idAddDiffeomorph hK hu hn) = fun x ↦ x + u x :=
  (rfl)

end LipschitzWith

/-! ### Families of perturbations -/

namespace LipschitzWith

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {u : E → E} {K : ℝ≥0}

variable [CompleteSpace E]

end Family

section SmoothFamily

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [CompleteSpace E] {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕂 P] [CompleteSpace P]
  {u : E → E} {K : ℝ≥0} {n : WithTop ℕ∞}

end SmoothFamily

end LipschitzWith

namespace ContDiff

/-- A map whose derivative is uniformly within a constant less than one of the identity
is a global diffeomorphism. -/
theorem exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {n : WithTop ℕ∞} {f : E → E} (hf : ContDiff 𝕜 n f) (hn : 1 ≤ n)
    {c : ℝ≥0} (hc : c < 1)
    (hclose : ∀ x, ‖fderiv 𝕜 f x - ContinuousLinearMap.id 𝕜 E‖ ≤ c) :
    ∃ e : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E, ∀ x, e x = f x := by
  have hu := hf.sub contDiff_id
  have hd := hf.differentiable (zero_lt_one.trans_le hn).ne'
  have hlip : LipschitzWith c (fun x ↦ f x - x) :=
    lipschitzWith_of_nnNorm_fderiv_le (hd.sub differentiable_id) fun x ↦ by
      rw [fderiv_fun_sub (hd x) differentiableAt_fun_id, fderiv_fun_id]
      exact_mod_cast hclose x
  exact ⟨hlip.idAddDiffeomorph hc hu hn, fun x ↦ by
    simp only [LipschitzWith.coe_idAddDiffeomorph, add_sub_cancel]⟩

end ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end TauCeti
