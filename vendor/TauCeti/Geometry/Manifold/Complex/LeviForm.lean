/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Complex/LeviForm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Hessian
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Topology.Algebra.Module.BilinearForm
public import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# The Levi form on a complex manifold

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, and let `f : M → ℝ`. The **Levi form**
`TauCeti.manifoldLeviForm E f x` of `f` at `x` is the Levi form `TauCeti.leviForm` of the
coordinate expression of `f` in the preferred chart at `x`. It is a sesquilinear form on the model
space `E`, which is the tangent space at `x`.

Unlike the real Hessian, the Levi form of a function which is real `C²` at `x` is intrinsic at
every point: in any chart `e` at `x` of the holomorphic `C²` maximal atlas, the Levi form of the
coordinate expression `f ∘ e.symm`, evaluated on the images of tangent vectors under the derivative
of `e`, is `TauCeti.manifoldLeviForm E f x`. This is because the second derivative of a holomorphic
chart transition is complex bilinear and does not contribute to the Levi form.

The underlying real manifold of `M` is modelled on `𝓘(ℝ, E)`, with the same charts, and its
holomorphic charts are real `C²` charts (`IsManifold.maximalAtlas_subset_restrictScalars`). Its
critical Hessian `TauCeti.criticalHessian 𝓘(ℝ, E) f x` is the real second derivative in the
preferred chart, and the Levi form of `f` is the Levi form of this real bilinear form. In
particular, for `C²` `f` the diagonal of the Levi form is one quarter of
`Hess f(v, v) + Hess f(I • v, I • v)`. At a critical point the critical Hessian is intrinsic as
well, and this diagonal may be computed from the real Hessian in any real `C²` chart.
Strict plurisubharmonicity and strong `q`-pseudoconvexity of `f` at `x` are positivity conditions
on `TauCeti.manifoldLeviForm E f x`, so for `f` real `C²` at `x` they may be checked in any
holomorphic chart. Consequently the index bounds of strongly `q`-pseudoconvex functions hold for
the manifold Morse index: at a critical point where `f` is strongly `q`-pseudoconvex, the Morse
index is at most `dim_ℂ E + q`.

## Main definitions

* `TauCeti.manifoldLeviForm E f x`: the Levi form of `f` at `x`, computed in the preferred chart.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt E f x`,
  `TauCeti.IsManifoldStronglyPseudoconvexAt E q f x`: positive definiteness of the Levi form at
  `x`, on all of `E` or on a complex subspace of codimension at most `q`.

## Main results

* `TauCeti.leviForm_comp_symm_apply_of_mem_maximalAtlas`: for `f` real `C²` at `x`, the Levi
  form of the coordinate expression in any holomorphic `C²` chart at `x` is the manifold Levi
  form.
* `TauCeti.tendsto_manifoldLeviForm_tangentCoordChange`: for `f` real `C²` at `x₀`, the Levi form
  read in the chart at `x₀` is continuous at `x₀`.
* `TauCeti.re_manifoldLeviForm_apply`, `TauCeti.im_manifoldLeviForm_apply`: the real and imaginary
  parts of the Levi form in terms of the real critical Hessian.
* `TauCeti.manifoldLeviForm_apply_self`: for `C²` `f`, its diagonal is the real number
  `(Hess f(v, v) + Hess f(I • v, I • v)) / 4`.
* `TauCeti.re_manifoldLeviForm_apply_self_nonpos_of_isLocalMax`: at a local maximum of a `C²`
  function, the Levi form is negative semidefinite.
* `TauCeti.manifoldLeviForm_add`, `TauCeti.manifoldLeviForm_neg`, `TauCeti.manifoldLeviForm_smul`,
  `TauCeti.manifoldLeviForm_mul_apply`, `TauCeti.manifoldLeviForm_scalar_comp_apply`: the sum,
  negation, scalar multiple, product and composition rules, and `TauCeti.manifoldLeviForm_const`:
  the Levi form of a constant function vanishes.
* `TauCeti.manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero`: product rule at a first-order zero.
* `TauCeti.manifoldLeviForm_I_smul_I_smul`: invariance under `I • ·` in both arguments.
* `TauCeti.manifoldLeviForm_comp_apply`: the pullback rule under a complex `C²` map.
* `TauCeti.le_re_manifoldLeviForm_scalar_comp_apply_self`: post-composition with an increasing
  convex function preserves positivity of the Levi form.
* `TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff_criticalHessian`: strict plurisubharmonicity
  in terms of the real critical Hessian.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.scalar_comp` and
  `TauCeti.IsManifoldStronglyPseudoconvexAt.scalar_comp`: increasing convex post-composition
  preserves the corresponding positivity conditions.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.eventually_atTop_add_smul`: a large multiple
  of a strictly plurisubharmonic function makes a sum strictly plurisubharmonic at a point,
  by `IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add`.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp` and
  `TauCeti.IsManifoldStronglyPseudoconvexAt.comp`: the positivity conditions restrict along
  holomorphic immersions.
* `TauCeti.re_manifoldLeviForm_apply_of_mem_maximalAtlas` and
  `TauCeti.im_manifoldLeviForm_apply_of_mem_maximalAtlas`: at a critical point, the real and
  imaginary parts may be computed from the real Hessian in any real `C²` chart.
* `TauCeti.manifoldLeviForm_apply_self_of_mem_maximalAtlas`: at a critical point the same holds
  with the real Hessian computed in any real `C²` chart.
* `TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas` and
  `TauCeti.isManifoldStronglyPseudoconvexAt_iff_of_mem_maximalAtlas`: for `f` real `C²` at `x`,
  these positivity conditions may be checked in any holomorphic chart.
* `TauCeti.IsManifoldStronglyPseudoconvexAt.manifoldMorseIndex_le`,
  `TauCeti.IsManifoldStronglyPseudoconvexAt.manifoldMorseIndex_le_of_mem_criticalPoints`, and
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.manifoldMorseIndex_le`: the manifold Morse index
  bounds `λ ≤ n + q` and `λ ≤ n` at critical points.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
* R. Hain, *Notes on the Morse theory of complex manifolds*, Section 2.
-/

public section

open Complex Filter Function Module Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℝ} {x : M}

variable (E) in
/-- The **Levi form** of a real function `f` on a complex manifold at `x`: the Levi form of the
coordinate expression of `f` in the preferred chart at `x`. It is a sesquilinear form on the model
space `E`, which is the tangent space `TangentSpace 𝓘(ℂ, E) x`. By
`TauCeti.leviForm_comp_symm_apply_of_mem_maximalAtlas`, when `f` is real `C²` at `x` it may be
computed in any chart at `x` of the holomorphic `C²` maximal atlas. -/
def manifoldLeviForm (f : M → ℝ) (x : M) : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  leviForm (f ∘ (chartAt E x).symm) (chartAt E x x)

/-- The manifold Levi form is the Levi form of the coordinate expression in the preferred chart. -/
theorem manifoldLeviForm_def :
    manifoldLeviForm E f x = leviForm (f ∘ (chartAt E x).symm) (chartAt E x x) :=
  (rfl)

/-- On the model space itself, whose preferred charts are the identity, the manifold Levi form is
the Levi form. -/
@[simp]
theorem manifoldLeviForm_eq_leviForm (u : E → ℝ) (z : E) :
    manifoldLeviForm E u z = leviForm u z := by
  simp only [manifoldLeviForm_def, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, comp_id, id_eq]

/-- The Levi form of a function depends only on its germ. -/
theorem manifoldLeviForm_congr_of_eventuallyEq {g : M → ℝ} (hfg : f =ᶠ[𝓝 x] g) :
    manifoldLeviForm E f x = manifoldLeviForm E g x := by
  have hchart : (chartAt E x).symm (chartAt E x x) = x :=
    (chartAt E x).left_inv (mem_chart_source E x)
  have hfg' : f ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)] g ∘ (chartAt E x).symm :=
    (hchart ▸ hfg).comp_tendsto ((chartAt E x).continuousAt_symm (mem_chart_target E x))
  rw [manifoldLeviForm_def, manifoldLeviForm_def, leviForm_congr_of_eventuallyEq hfg']

/-! ### Comparison with the real critical Hessian -/

/-- The real part of the Levi form is one quarter of the sum
`Hess f(v, w) + Hess f(I • v, I • w)` of critical-Hessian values, that is, one half of the
`I`-invariant part of the critical Hessian. -/
@[simp]
theorem re_manifoldLeviForm_apply (v w : E) :
    (manifoldLeviForm E f x v w).re =
      (criticalHessian 𝓘(ℝ, E) f x v w + criticalHessian 𝓘(ℝ, E) f x (I • v) (I • w)) / 4 := by
  rw [manifoldLeviForm_def, re_leviForm_apply, fderiv_fderiv_comp_chartAt_symm,
    fderiv_fderiv_comp_chartAt_symm]

/-- The imaginary part of the Levi form is one quarter of the mixed difference
`Hess f(I • v, w) - Hess f(v, I • w)` of critical-Hessian values. Only the `I`-invariant part of
the critical Hessian contributes; its `I`-anti-invariant part cancels in this difference. -/
@[simp]
theorem im_manifoldLeviForm_apply (v w : E) :
    (manifoldLeviForm E f x v w).im =
      (criticalHessian 𝓘(ℝ, E) f x (I • v) w - criticalHessian 𝓘(ℝ, E) f x v (I • w)) / 4 := by
  rw [manifoldLeviForm_def, im_leviForm_apply, fderiv_fderiv_comp_chartAt_symm,
    fderiv_fderiv_comp_chartAt_symm]

/-- The Levi form of a function which is `C²` at `x` is Hermitian. -/
theorem isSymm_manifoldLeviForm (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) :
    (manifoldLeviForm E f x).IsSymm :=
  isSymm_leviForm hf.contDiffAt_comp_chartAt_symm

/-- **The Levi form at a local maximum.** If `f` is `C²` at a local maximum `x`, the real part of
`L_f(x)(v, v)` is nonpositive. -/
theorem re_manifoldLeviForm_apply_self_nonpos_of_isLocalMax
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (hmax : IsLocalMax f x) (v : E) :
    (manifoldLeviForm E f x v v).re ≤ 0 := by
  have hx : (chartAt E x).symm (chartAt E x x) = x := (chartAt E x).left_inv (mem_chart_source E x)
  have hmax' : IsLocalMax (f ∘ (chartAt E x).symm) (chartAt E x x) :=
    IsLocalMax.comp_continuous (hx.symm ▸ hmax)
      ((chartAt E x).continuousAt_symm (mem_chart_target E x))
  rw [manifoldLeviForm_def]
  exact re_leviForm_nonpos_of_isLocalMax hf.contDiffAt_comp_chartAt_symm hmax' v

/-! ### Algebraic rules -/

/-- The Levi form on a complex manifold is invariant under applying the complex structure `I • ·`
to both arguments. -/
theorem manifoldLeviForm_I_smul_I_smul (f : M → ℝ) (x : M) (v w : E) :
    manifoldLeviForm E f x (I • v) (I • w) = manifoldLeviForm E f x v w :=
  leviForm_I_smul_I_smul (f ∘ (chartAt E x).symm) (chartAt E x x) v w

/-- **The product rule** for the Levi form on a complex manifold. Writing `∂f` for the
complex-linear extension `StrongDual.extendRCLike` of the real differential `mvfderiv 𝓘(ℝ, E) f x`,
the Levi form of `f g` at `x` is `f(x) L g + g(x) L f + (conj (∂f v) ∂g w + conj (∂g v) ∂f w) / 4`.
-/
theorem manifoldLeviForm_mul_apply {g : M → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 g x) (v w : E) :
    manifoldLeviForm E (f * g) x v w =
      f x * manifoldLeviForm E g x v w + g x * manifoldLeviForm E f x v w +
        (4 : ℂ)⁻¹ *
          (conj ((StrongDual.extendRCLike (F := E) (mvfderiv 𝓘(ℝ, E) f x) : StrongDual ℂ E) v) *
              (StrongDual.extendRCLike (F := E) (mvfderiv 𝓘(ℝ, E) g x) : StrongDual ℂ E) w +
            conj ((StrongDual.extendRCLike (F := E) (mvfderiv 𝓘(ℝ, E) g x) : StrongDual ℂ E) v) *
              (StrongDual.extendRCLike (F := E) (mvfderiv 𝓘(ℝ, E) f x) : StrongDual ℂ E) w) := by
  have h := leviForm_mul_apply hf.contDiffAt_comp_chartAt_symm
    hg.contDiffAt_comp_chartAt_symm v w
  rwa [TauCeti.fderiv_comp_chartAt_symm (g := f),
    TauCeti.fderiv_comp_chartAt_symm (g := g), comp_apply, comp_apply,
    (chartAt E x).left_inv (mem_chart_source E x)] at h

section Pullback

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N]
  [ChartedSpace F N] {g : M → N} {u : N → ℝ}

/-- **The holomorphic pullback rule** for the Levi form on complex manifolds. If `g` is complex
`C²` at `x` and `u` is real `C²` at `g x`, then the Levi form of `u ∘ g` is the pullback of the
Levi form of `u` by the complex manifold derivative of `g`. -/
theorem manifoldLeviForm_comp_apply (hu : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 u (g x))
    (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) 2 g x) (v w : E) :
    manifoldLeviForm E (u ∘ g) x v w =
      manifoldLeviForm F u (g x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g x v)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g x w) := by
  let G : E → F := chartAt F (g x) ∘ g ∘ (chartAt E x).symm
  have hx' : (chartAt E x).symm (chartAt E x x) = x :=
    (chartAt E x).left_inv (mem_chart_source E x)
  have hG : ContDiffAt ℂ 2 G (chartAt E x x) := hg.contDiffAt_writtenInExtChartAt
  have hGx : G (chartAt E x x) = chartAt F (g x) (g x) := by
    simp only [G, Function.comp_apply, hx']
  have hD : fderiv ℂ G (chartAt E x x) = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g x := by
    rw [(hg.mdifferentiableAt (by norm_num)).mfderiv_abuse]
    have hcoord : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x g = G := by
      ext z
      rfl
    rw [hcoord, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply]
  have hcomp : (u ∘ g) ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)]
      (u ∘ (chartAt F (g x)).symm) ∘ G := by
    have hcont : Tendsto (g ∘ (chartAt E x).symm) (𝓝 (chartAt E x x)) (𝓝 (g x)) := by
      simpa only [ContinuousAt, Function.comp_apply, hx'] using hg.continuousAt.comp_of_eq
        ((chartAt E x).continuousAt_symm (mem_chart_target E x)) hx'
    have hmem : (g ∘ (chartAt E x).symm) ⁻¹' (chartAt F (g x)).source ∈
        𝓝 (chartAt E x x) :=
      hcont ((chartAt F (g x)).open_source.mem_nhds (mem_chart_source F (g x)))
    filter_upwards [hmem] with z hz
    simp only [G, Function.comp_apply]
    have hz' : g ((chartAt E x).symm z) ∈ (chartAt F (g x)).source := hz
    rw [(chartAt F (g x)).left_inv hz']
  rw [manifoldLeviForm_def, manifoldLeviForm_def, leviForm_congr_of_eventuallyEq hcomp]
  rw [TauCeti.leviForm_comp_apply (hGx ▸ hu.contDiffAt_comp_chartAt_symm) hG, hGx, hD]
  rfl

end Pullback

/-! ### Independence of the holomorphic chart -/

section Chart

variable {e : OpenPartialHomeomorph M E}

end Chart

/-! ### Strict plurisubharmonicity and strong pseudoconvexity -/

section Positivity

section Pullback

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N]
  [ChartedSpace F N] {g : M → N} {u : N → ℝ}

end Pullback

variable {e : OpenPartialHomeomorph M E}

end Positivity

/-! ### Critical points -/

section Critical

variable {e : OpenPartialHomeomorph M E}

variable [FiniteDimensional ℂ E]

end Critical

end TauCeti
