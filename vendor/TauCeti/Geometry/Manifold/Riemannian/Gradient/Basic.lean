/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/Gradient/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The gradient of a function on a Riemannian manifold

On a manifold `M` whose tangent spaces carry a Riemannian metric, the **gradient** of a function
`f : M → ℝ` at `x` is the tangent vector `grad f x` dual to the differential `df_x` through the
metric: `⟪grad f x, v⟫ = df_x v` for every tangent vector `v`. It is the fibrewise Riesz dual
`Riemannian.Tensor.rieszDual` of `df_x`.

The gradient within a subset is similarly the fibrewise Riesz dual of `mvfderivWithin`.
Its characteristic equations, uniqueness, vanishing, and neighbourhood-restriction laws require
only the pointwise Riemannian bundle structure.

For a `C^{n+1}` function and a `C^n` metric, the gradient is a `C^n` vector field: the evaluations
of `df` on a chart-local frame are `C^n`, and so is the Riesz dual of such a field of covectors
(`Riemannian.Tensor.contMDiffAt_rieszDual`).

## Main declarations

* `TauCeti.Manifold.mgradient`: the gradient of a function.
* `TauCeti.Manifold.mgradientWithin`: the gradient within a subset.
* `TauCeti.Manifold.inner_mgradient`: its characteristic property
  `⟪grad f x, v⟫ = df_x v`, and `TauCeti.Manifold.eq_mgradient_iff`, which identifies the
  gradient from it.
* `TauCeti.Manifold.toLinearMap_mvfderiv_eq_innerₗ_mgradient`: the same property for the bundled
  linear form, `df_x = ⟪grad f x, ·⟫`.
* `TauCeti.Manifold.exists_contMDiffMap_mgradient_eq`: every tangent vector is the gradient of a
  smooth function.
* `IsMIntegralCurve.comp_neg_neg_mgradient`: reversing time turns a negative gradient
  trajectory of `f` into one of `-f`.
* `TauCeti.Manifold.sum_norm_mgradient_mul_sq_le`: localizing the energy density along a partition
  of unity by squares, `∑ᵢ |∇(gᵢ u)|² ≤ (1 + δ) |∇u|² + (1 + δ⁻¹) u² ∑ᵢ |∇gᵢ|²` when
  `∑ᵢ gᵢ² = 1`.
* `TauCeti.Manifold.mgradient_eq_zero_iff`: the gradient vanishes exactly where the
  differential does, and `TauCeti.Manifold.norm_mgradient_eq_norm_mvfderiv`: it has the same
  length as the differential.
* `TauCeti.Manifold.contMDiffAt_mgradient`: the gradient of a function that is `C^{n+1}` at a
  point for a `C^n` metric is `C^n` at that point.
* `TauCeti.Manifold.contMDiff_mgradient`: the gradient of a `C^{n+1}` function for a `C^n`
  metric is a `C^n` vector field.
* `TauCeti.Manifold.contMDiff_mgradient_infty`: the gradient of a `C^∞` function for a `C^∞`
  metric is a `C^∞` vector field.
* `TauCeti.Manifold.continuous_inner_mgradient`: the inner product of the gradients of two `C¹`
  functions is continuous, and so are the length `TauCeti.Manifold.continuous_norm_mgradient` and
  squared length `TauCeti.Manifold.continuous_norm_sq_mgradient` of the gradient.
* `TauCeti.Manifold.mdifferentiableAt_mgradient` and
  `TauCeti.Manifold.mdifferentiable_mgradient`: a `C²` germ or function has a differentiable
  Riemannian gradient section.
* `TauCeti.Manifold.mgradient_add_eventuallyEq`: the gradient is additive near a point near which
  both functions are differentiable.
* `TauCeti.Manifold.contMDiff_neg_mgradient`: so is the negative gradient, and
  `TauCeti.Manifold.contMDiff_neg_mgradient_one` states its `C¹` case for a `C²` function.
* `TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient`: for a
  continuous metric, the differential of `f` read in a chart is locally bounded by a multiple of
  the length of the gradient. This is how coordinate estimates for `df` become metric estimates.
* `TauCeti.Manifold.eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm`: the
  sharp converse, comparing the length of the gradient near `p` with the length, for the metric
  at `p`, of the coordinate differential, up to a factor arbitrarily close to `1`, and
  `TauCeti.Manifold.exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm`, its
  coarser form bounding the gradient by a fixed multiple of the plain coordinate differential.
* `TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_comp_le_mul_norm_mgradient`: the
  sharp form of the first comparison, bounding the length of the coordinate differential, for the
  metric at `p`, by the length of the gradient up to a factor arbitrarily close to `1`.
-/

public section

open Bundle Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open Riemannian.Tensor

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **gradient** of a function `f : M → ℝ` at `x` for the Riemannian metric: the tangent
vector dual to the differential `df_x`, so that `⟪grad f x, v⟫ = df_x v`. -/
noncomputable def mgradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  rieszDual x (mvfderiv I f x)

/-- The gradient is the fibrewise Riesz dual of the manifold derivative. -/
theorem mgradient_def (f : M → ℝ) (x : M) :
    mgradient I f x = rieszDual x (mvfderiv I f x) := by
  rw [mgradient]

variable {f : M → ℝ} {x : M}

/-- The characteristic property of the gradient: `⟪grad f x, v⟫ = df_x v`. -/
@[simp]
theorem inner_mgradient (v : TangentSpace I x) :
    inner ℝ (mgradient I f x) v = mvfderiv I f x v :=
  inner_rieszDual _ v

/-- The characteristic property of the gradient: `⟪v, grad f x⟫ = df_x v`. -/
@[simp]
theorem inner_mgradient_right (v : TangentSpace I x) :
    inner ℝ v (mgradient I f x) = mvfderiv I f x v := by
  rw [real_inner_comm, inner_mgradient]

/-- The gradient vanishes exactly where the differential does. -/
@[simp]
theorem mgradient_eq_zero_iff : mgradient I f x = 0 ↔ mvfderiv I f x = 0 := by
  rw [mgradient, LinearIsometryEquiv.map_eq_zero_iff]

section Comp

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {ι : N → M} {y : N}
  {u : TangentSpace J y}

end Comp

/-- The gradient has the same length as the differential it represents: the Riesz equivalence is
an isometry. -/
theorem norm_mgradient_eq_norm_mvfderiv (f : M → ℝ) (x : M) :
    ‖mgradient I f x‖ = ‖mvfderiv I f x‖ :=
  (rieszDual x).norm_map _

variable {s : Set M}

/-- **The gradient is smooth.** For a `C^n` Riemannian metric, the gradient of a `C^{n+1}`
function is a `C^n` vector field at a point. -/
theorem contMDiffAt_mgradient {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I I.tangent n (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
  rw [contMDiffAt_iff_le_ne_infty]
  intro m hmn hm
  have hmn' : m + 1 ≤ n + 1 := by gcongr
  let _ : IsManifold I (m + 1) M := IsManifold.of_le hmn'
  let _ : IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hmn
  have hfm : ContMDiffAt I 𝓘(ℝ) (m + 1) f x := hf.of_le hmn'
  have hm' : m + 1 ≠ ∞ := by simpa using hm
  rcases (contMDiffWithinAt_univ.2 hfm).contMDiffOn'
      (m := m + 1) le_rfl (fun h ↦ (hm' h).elim) with ⟨u, hu, hxu, hfu⟩
  simp only [Set.insert_eq_of_mem, Set.mem_univ, Set.univ_inter] at hfu
  have hopen : IsOpen (chartAt H x).source := (chartAt H x).open_source
  refine contMDiffAt_rieszDual x (mem_chart_source H x) fun j ↦ ?_
  have hframe := contMDiffOn_chartLocalFrame (I := I) (n := m) x j
  rw [TangentBundle.trivializationAt_baseSet] at hframe
  let s := u ∩ (chartAt H x).source
  have hs : IsOpen s := hu.inter hopen
  have hfs : ContMDiffOn I 𝓘(ℝ) (m + 1) f s := hfu.mono Set.inter_subset_left
  have hframes : ContMDiffOn I (I.prod 𝓘(ℝ, E)) m
      (fun y : M ↦ TotalSpace.mk' E y
        (Riemannian.Tensor.chartLocalFrame (I := I) x j y)) s :=
    hframe.mono Set.inter_subset_right
  exact (hfs.contMDiffOn_mvfderiv_apply hs hframes le_rfl).contMDiffAt
    (hs.mem_nhds ⟨hxu, mem_chart_source H x⟩)

/-- A function that is `C²` at a point has a differentiable Riemannian gradient section
there. -/
theorem mdifferentiableAt_mgradient [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  exact (contMDiffAt_mgradient (I := I) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt (by simp)

/-- A `C²` function has a differentiable Riemannian gradient section. -/
theorem mdifferentiable_mgradient {f : M → ℝ} [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    MDifferentiable I I.tangent
      (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) :=
  fun x ↦ mdifferentiableAt_mgradient (hf x)

/-! ### Comparison with the differential in a chart -/

end TauCeti.Manifold
