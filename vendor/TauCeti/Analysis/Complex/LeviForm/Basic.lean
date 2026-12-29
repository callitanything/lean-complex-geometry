/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/LeviForm/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Extend
public import TauCeti.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.LinearAlgebra.Complex.Finrank
public import TauCeti.LinearAlgebra.Complex.LeviForm

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# The Levi form of a real function on a complex vector space

For a real-valued function `f` on a complex normed space `V`, the **Levi form** of `f` at `x` is
the Levi form `LinearMap.BilinForm.leviForm` of its real second derivative `D²f(x)`:
the sesquilinear form `leviForm f x` whose real and imaginary parts are

`Re (leviForm f x v w) = (D²f(x)(v, w) + D²f(x)(I • v, I • w)) / 4`,
`Im (leviForm f x v w) = (D²f(x)(I • v, w) - D²f(x)(v, I • w)) / 4`.

In holomorphic coordinates `z_j = x_j + I y_j` with coordinate vectors `e_j`, its matrix entries
are the Wirtinger second derivatives, with the arguments reversed: for `C²` `f`,
`leviForm f x (e_k) (e_j) = ∂²f / ∂z_j ∂(conj z_k)`. For `C²` `f` its diagonal value
`leviForm f x v v` is the real number `(D²f(x)(v, v) + D²f(x)(I • v, I • v)) / 4`. Unlike the
real Hessian, which is intrinsic only at critical points, the Levi form transforms as a Hermitian
form under holomorphic changes of variables at every point. Positive definiteness of the Levi form
is strict plurisubharmonicity.

This file gives the calculus of the Levi form: its value on the diagonal in terms of the Hessian
quadratic form, Hermitian symmetry, the sum rule, the product rule, the rule for post-composition
with a function of one real variable, invariance under holomorphic maps, and the vanishing of the
Levi form of the real part of a holomorphic function.

It also shows that strict positivity of the Levi form survives small `C²` perturbations. The
real part of the Levi diagonal moves by at most `‖D²g(y) - D²f(x)‖ ‖v‖² / 2` when `(f, x)` is
replaced by `(g, y)`. On a finite-dimensional space a Levi form which depends continuously on
the point and is positive definite at every point of a compact set has a uniform lower bound
`c ‖v‖²` there, and the set of continuous bilinear forms with positive definite Levi form is open.
Consequently, for `f` whose second derivative is continuous on a set `U`, strict Levi positivity
of `f` on `U` is open in the fine (Whitney) `C²` topology: it survives every perturbation whose
second derivative stays within a continuous positive tolerance `ε(x)` of that of `f`.

Finally, it gives the inertia of a Levi flat function, such as the real part of a holomorphic
function.

## Main definitions

* `TauCeti.leviForm f x`: the Levi form of `f : V → ℝ` at `x`.
* `TauCeti.imLeviFormCLM f x`: the imaginary part of the Levi form of `f` at `x`, as a continuous
  real bilinear form.

## Main results

* `ContinuousAt.leviForm_apply`: the Levi form on fixed vectors is continuous wherever the second
  derivative is.
* `TauCeti.leviForm_apply_self`: the diagonal of the Levi form is one quarter of
  `Hess f(v, v) + Hess f(I • v, I • v)`.
* `TauCeti.re_leviForm_nonpos_of_isLocalMax`: at a local maximum, the Levi form is nonpositive
  on every diagonal.
* `TauCeti.isSymm_leviForm`: the Levi form of a `C²` function is Hermitian.
* `TauCeti.leviForm_add`, `TauCeti.leviForm_sum`, `TauCeti.leviForm_neg`,
  `TauCeti.leviForm_smul`: the Levi form is real linear in the function.
* `TauCeti.imLeviFormCLM_add`, `TauCeti.imLeviFormCLM_neg`, `TauCeti.imLeviFormCLM_smul`: so is
  its imaginary part.
* `TauCeti.leviForm_const`: the Levi form vanishes on constants.
* `TauCeti.leviForm_I_smul_I_smul`: the Levi form is invariant under `I • ·` in both arguments.
* `TauCeti.leviForm_mul_apply`: the product rule
  `L(f g) = f L g + g L f + (conj (∂f) ⊗ ∂g + conj (∂g) ⊗ ∂f)`.
* `TauCeti.leviForm_scalar_comp_apply`: the composition rule
  `L(φ ∘ f) = φ'(f) L f + φ''(f) conj (∂f) ⊗ ∂f`, and
  `TauCeti.le_re_leviForm_scalar_comp_apply_self`: where `φ'' ≥ 0`, the diagonal of `L(φ ∘ f)`
  dominates `φ'(f)` times the diagonal of `L f`.
* `TauCeti.leviForm_comp_apply`: invariance under holomorphic maps,
  `L(f ∘ g)(v, w) = L f(Dg v, Dg w)`; in particular the Levi form transforms as a Hermitian form
  under holomorphic changes of coordinates.
* `TauCeti.hessianQuadraticForm_re`, `TauCeti.leviForm_re_eq_zero`: the real Hessian of the real
  part of a holomorphic function is the real part of its complex Hessian, and its Levi form
  vanishes (it is pluriharmonic).
* `TauCeti.leviForm_log_norm_sq_eq_zero`: `log ‖g‖²` is pluriharmonic where the holomorphic
  function `g` does not vanish.
* `TauCeti.leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq`: a holomorphic map carries the
  Levi form of `ψ` to that of `φ` when its pullback of `φ` is `ψ + log ‖h‖²` for a holomorphic,
  nonvanishing `h`.
* `TauCeti.abs_re_leviForm_apply_self_sub_le`: the Levi diagonal is Lipschitz in the second
  derivative, with constant `‖v‖² / 2`.
* `IsCompact.exists_pos_mul_sq_norm_le_re_leviForm`: a continuous family of bilinear forms whose
  Levi forms are positive definite on a compact set has a uniform lower bound `c ‖v‖²` there.
* `IsCompact.exists_pos_forall_sub_mul_sq_norm_le_re_leviForm`: for `f` with second derivative
  continuous on a compact set `K` and Levi form positive definite there, the Levi form has a
  uniform lower bound `c ‖v‖²` on `K`, which a perturbation lowers by at most half the change of
  the second derivative.
* `TauCeti.isOpen_setOf_forall_re_leviForm_toBilinForm_pos`: positive definiteness of the Levi
  form is an open condition on continuous bilinear forms.
* `TauCeti.exists_continuousOn_pos_forall_re_leviForm_pos`: strict Levi positivity is open in the
  fine `C²` topology, with a continuous positive tolerance function.
* `TauCeti.morseIndex_neg_eq_of_leviForm_eq_zero`,
  `TauCeti.morseIndex_eq_finrank_of_leviForm_eq_zero`: if the Levi form vanishes, then
  multiplication by `I` exchanges the positive and negative directions of the Hessian, so a
  nondegenerate Hessian has Morse index the complex dimension.

Here `∂f = (Df(x)(·) - I * Df(x)(I • ·)) / 2` is the complex-linear part of the real
differential. The statements use the complex-linear extension
`StrongDual.extendRCLike (Df(x)) = 2 ∂f`, which accounts for their factor `1/4`.

## References

* R. Hain, *Notes on the Morse theory of complex manifolds*.
* L. Hörmander, *An introduction to complex analysis in several variables*, Chapter II.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
-/

public section

open Complex ComplexConjugate Filter Metric Set Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {f g : V → ℝ} {x : V}

/-- The **Levi form** of a real function `f` at `x`: the sesquilinear form
`(D²f(x)(v, w) + D²f(x)(I • v, I • w) + I * (D²f(x)(I • v, w) - D²f(x)(v, I • w))) / 4`,
conjugate-linear in `v` and complex-linear in `w`. Its matrix entries in holomorphic coordinates
are the Wirtinger derivatives, with the arguments reversed: for `C²` `f` and coordinate vectors
`e_j`, `leviForm f x (e_k) (e_j) = ∂²f / ∂z_j ∂(conj z_k)`. -/
noncomputable def leviForm (f : V → ℝ) (x : V) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  (fderiv ℝ (fderiv ℝ f) x).toBilinForm.leviForm

theorem leviForm_def (f : V → ℝ) (x : V) :
    leviForm f x = (fderiv ℝ (fderiv ℝ f) x).toBilinForm.leviForm :=
  (rfl)

/-- The real part of the Levi form. -/
@[simp]
theorem re_leviForm_apply (f : V → ℝ) (x v w : V) :
    (leviForm f x v w).re =
      (fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ (fderiv ℝ f) x (I • v) (I • w)) / 4 := by
  simp [leviForm_def]

/-- The imaginary part of the Levi form. -/
@[simp]
theorem im_leviForm_apply (f : V → ℝ) (x v w : V) :
    (leviForm f x v w).im =
      (fderiv ℝ (fderiv ℝ f) x (I • v) w - fderiv ℝ (fderiv ℝ f) x v (I • w)) / 4 := by
  simp [leviForm_def]

/-- The imaginary part `(v, w) ↦ Im L_f(x)(v, w)` of the Levi form of `f : V → ℝ` at `x`, as a
continuous real bilinear form: `(D²f(I • v, w) - D²f(v, I • w)) / 4`. -/
noncomputable def imLeviFormCLM (f : V → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) x).comp (ContinuousLinearMap.lsmul ℝ ℂ I) -
    ((fderiv ℝ (fderiv ℝ f) x).flip.comp (ContinuousLinearMap.lsmul ℝ ℂ I)).flip)

/-- The bilinear form `TauCeti.imLeviFormCLM f x` is the imaginary part of the Levi form. -/
@[simp]
theorem imLeviFormCLM_apply (f : V → ℝ) (x v w : V) :
    imLeviFormCLM f x v w = (leviForm f x v w).im := by
  rw [im_leviForm_apply]
  simp [imLeviFormCLM]
  ring

/-- The imaginary part of the Levi form of a constant function vanishes. -/
@[simp]
theorem imLeviFormCLM_const (c : ℝ) (x : V) : imLeviFormCLM (fun _ : V ↦ c) x = 0 := by
  ext v w
  simp [imLeviFormCLM]

/-- At a local maximum of a real `C²` function, the Levi form is nonpositive on the diagonal. -/
theorem re_leviForm_nonpos_of_isLocalMax (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) (v : V) : (leviForm f x v v).re ≤ 0 := by
  rw [re_leviForm_apply]
  have hnear := hf.eventually_differentiableAt (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (fderiv_fderiv_self_nonpos_of_isLocalMax hnear hmax v)
      (fderiv_fderiv_self_nonpos_of_isLocalMax hnear hmax (Complex.I • v))) (by norm_num)

/-- The Levi form of a `C²` function is Hermitian. -/
theorem isSymm_leviForm (hf : ContDiffAt ℝ 2 f x) : (leviForm f x).IsSymm := by
  have hB : (fderiv ℝ (fderiv ℝ f) x).toBilinForm.IsSymm := ⟨hf.isSymmSndFDerivAt (by simp)⟩
  exact LinearMap.BilinForm.isSymm_leviForm hB

/-- The Levi form depends only on the germ of the function at the point. -/
theorem leviForm_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) : leviForm f x = leviForm g x := by
  rw [leviForm_def, leviForm_def, hfg.fderiv.fderiv_eq]

/-- **The sum rule.** -/
theorem leviForm_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    leviForm (f + g) x = leviForm f x + leviForm g x := by
  ext v w
  apply Complex.ext <;> simp [fderiv_fderiv_add hf hg] <;> ring

/-- Negating a function negates its Levi form. -/
@[simp]
theorem leviForm_neg (f : V → ℝ) (x : V) : leviForm (-f) x = -leviForm f x := by
  have hfd : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ (-f)) x = -fderiv ℝ (fderiv ℝ f) x := by
    rw [hfd, fderiv_neg]
  ext v w
  apply Complex.ext <;> simp [h2] <;> ring

/-- The Levi form is real homogeneous in the function. -/
@[simp]
theorem leviForm_smul (a : ℝ) (f : V → ℝ) (x : V) :
    leviForm (a • f) x = (a : ℂ) • leviForm f x := by
  rw [leviForm_def, leviForm_def, fderiv_fderiv_const_smul, ← LinearMap.BilinForm.leviForm_smul]
  exact congrArg _ (map_smul ContinuousLinearMap.toLinearMap₁₂ a _)

/-- The Levi form is invariant under applying the complex structure `I • ·` to both arguments,
because it is sesquilinear. -/
theorem leviForm_I_smul_I_smul (f : V → ℝ) (x v w : V) :
    leviForm f x (I • v) (I • w) = leviForm f x v w := by
  simp [← mul_assoc]

/-- **The sum rule** for the imaginary part of the Levi form. -/
theorem imLeviFormCLM_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    imLeviFormCLM (f + g) x = imLeviFormCLM f x + imLeviFormCLM g x := by
  ext v w
  simp [leviForm_add hf hg]

/-- Negating a function negates the imaginary part of its Levi form. -/
@[simp]
theorem imLeviFormCLM_neg (f : V → ℝ) (x : V) : imLeviFormCLM (-f) x = -imLeviFormCLM f x := by
  ext v w
  simp

/-- The imaginary part of the Levi form is real homogeneous in the function. -/
@[simp]
theorem imLeviFormCLM_smul (a : ℝ) (f : V → ℝ) (x : V) :
    imLeviFormCLM (a • f) x = a • imLeviFormCLM f x := by
  ext v w
  simp

/-- **The product rule** for the Levi form. Writing `∂f` for the complex-linear extension
`StrongDual.extendRCLike` of the real differential `Df(x)`, the Levi form of `f g` at `x` is
`f(x) L g + g(x) L f + (conj (∂f v) ∂g w + conj (∂g v) ∂f w) / 4`. -/
theorem leviForm_mul_apply (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : V) :
    leviForm (f * g) x v w =
      f x * leviForm g x v w + g x * leviForm f x v w +
        (4 : ℂ)⁻¹ * (conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v) *
            StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) w +
          conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v) *
            StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) w) := by
  apply Complex.ext <;>
  simp [fderiv_fderiv_mul_apply hf hg, StrongDual.extendRCLike_apply] <;> ring

/-- **Invariance under holomorphic maps.** If `g : W → V` is complex `C²` at `b` and `f` is real
`C²` at `g b`, then the Levi form of `f ∘ g` at `b` is the Levi form of `f` at `g b` evaluated on
the images under the complex derivative of `g`. The second derivative of `g` contributes to the
real Hessian of `f ∘ g` but not to its Levi form, because it is complex bilinear. -/
theorem leviForm_comp_apply {g : W → V} {b : W} (hf : ContDiffAt ℝ 2 f (g b))
    (hg : ContDiffAt ℂ 2 g b) (v w : W) :
    leviForm (f ∘ g) b v w = leviForm f (g b) (fderiv ℂ g b v) (fderiv ℂ g b w) := by
  have h1 (u : W) : fderiv ℝ g b u = fderiv ℂ g b u := by
    rw [(hg.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    rfl
  have h2 (u u' : W) : fderiv ℝ (fderiv ℝ g) b u u' = fderiv ℂ (fderiv ℂ g) b u u' :=
    hg.fderiv_fderiv_restrictScalars_apply u u'
  apply Complex.ext <;>
  simp [fderiv_fderiv_comp_apply hf (hg.restrict_scalars ℝ), h1, h2, smul_smul]
  ring

/-! ### The real part of a holomorphic function -/

/-! ### Perturbations of the Levi form -/

/-! ### Inertia of a Levi-flat function -/

end TauCeti
