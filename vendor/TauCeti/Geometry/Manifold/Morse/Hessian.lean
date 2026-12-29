/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Hessian.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# The critical Hessian on a manifold

The Hessian of a real function `f` at a critical point `x` of a manifold is a symmetric bilinear
form on the tangent space `TangentSpace I x`. Here it is defined as the second derivative of the
coordinate expression of `f` in the preferred extended chart at `x`; the tangent space at `x` is
the model vector space, so this is a continuous bilinear map on `TangentSpace I x`.

Away from critical points this second derivative depends on the chart (on a Riemannian manifold,
on the connection), because the second-order chain rule carries a first-order term. At a critical
point that term vanishes. The central result of this file is that, on a boundaryless manifold,
the critical Hessian of a `C²` function is then the pull-back of the Hessian computed in *any*
chart of the `C²` maximal atlas along the manifold derivative of that chart. In particular
nondegeneracy and the Morse index of a critical point may be computed in any such chart, and the
Morse index is the negative index of inertia of the critical Hessian.

## Main declarations

* `TauCeti.criticalHessian`: the Hessian at a point, as a bilinear form on its tangent space.
* `TauCeti.criticalHessian_apply_eq_fderiv_fderiv` and `TauCeti.fderiv_fderiv_comp_chartAt_symm`:
  the critical Hessian evaluated in the preferred chart via model-space casts (and on a manifold
  modelled on a real normed space).
* `TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas`: at a critical point the critical Hessian
  is the Hessian in an arbitrary chart of the maximal atlas, composed with the chart derivative.
* `TauCeti.toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph`: at a critical
  point the critical Hessian is the Hessian of the coordinate expression in a partial
  diffeomorphism onto a normed space, such as a Darboux chart, composed with its derivative.
* `TauCeti.ker_criticalHessian_eq_comap_of_mem_maximalAtlas` and
  `TauCeti.finrank_ker_criticalHessian_eq_of_mem_maximalAtlas`: at a critical point the kernel of
  the critical Hessian is the preimage, under the chart derivative, of the kernel of the Hessian in
  any chart, so the two kernels have the same dimension.
* `ContMDiffAt.eventually_lt_of_criticalHessian_pos`: a positive-definite critical Hessian
  gives a strict local minimum for a `C²` function at an interior critical point of a
  finite-dimensional manifold.
* `ContMDiffAt.criticalHessian_self_nonneg_of_isLocalMin` and
  `ContMDiffAt.criticalHessian_self_nonpos_of_isLocalMax`: the necessary sign tests at an interior
  local extremum, without a metric or finite-dimensionality assumption.
* `IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_finrank_of_isLocalMax`: at a
  nondegenerate interior local maximum the Morse index is the dimension.
* `TauCeti.IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank`: a Morse function on a
  compact boundaryless manifold with a single critical point of index `dim M` has a strict maximum
  there.
* `TauCeti.criticalHessian_apply_swap`: the critical Hessian of a `C²` function is symmetric.
* `TauCeti.criticalHessian_apply_eq_mvfderiv`: at a critical point, differentiating `df(Y)`
  computes the Hessian against the value of the vector field `Y`.
* `TauCeti.mvfderiv_mvfderiv_extend_eq_criticalHessian`: at any interior point, differentiating
  `df(W)` along `v`, for `W` the vector field with constant coordinates `w` in the preferred chart,
  computes the Hessian `criticalHessian I f x v w`.
* `TauCeti.criticalHessian_mfderiv_apply_eq_zero`: the critical Hessian vanishes on directions
  tangent to a family of critical points.
* `TauCeti.criticalHessian_comp_apply`: the second-order chain rule at a critical point, for a
  `C²` map between boundaryless manifolds. `TauCeti.toQuadraticMap_toBilinForm_criticalHessian_comp`
  states it as an equality of quadratic forms precomposed with `dφ`.
* `TauCeti.criticalHessian_comp_snd_apply`: the critical Hessian of `(x, v) ↦ q v` on `M × V` is the
  second derivative of `q` on the second components.
  Its kernel is described by `TauCeti.criticalHessian_comp_snd_apply_eq_zero_iff`.
* `TauCeti.criticalHessian_mfderiv_eq_zero` and `TauCeti.range_mfderiv_le_radical_criticalHessian`:
  tangent vectors to a family of critical points lie in the kernel of the critical Hessian, which is
  the radical of its quadratic form (`TauCeti.radical_toQuadraticMap_toBilinForm_criticalHessian`).
* `TauCeti.isManifoldNondegenerateCriticalPoint_iff_criticalHessian`: an intrinsic
  characterization of nondegenerate critical points.
* `TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas` and
  `TauCeti.manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas`: nondegeneracy and the Morse index
  in an arbitrary chart.
* `TauCeti.eventually_manifoldMorseIndex_le`: the Morse index is lower semicontinuous on the
  critical set, read off from `TauCeti.eventually_morseIndex_le` in the preferred chart.
* `TauCeti.isMorseOn_iff_of_mem_maximalAtlas`: being Morse on a subset of a chart source, read in
  that chart.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_zero_iff` and
  `TauCeti.manifoldMorseIndex_eq_finrank_iff`: definiteness
  tests for the extreme indices.
* `Module.Basis.criticalHessianMatrix`: the Gram matrix of the critical Hessian in a
  tangent-space basis, with determinant, inertia, and definiteness comparisons
  (`Module.Basis.criticalHessianMatrix_posDef_iff` and
  `Module.Basis.neg_criticalHessianMatrix_posDef_iff`).
* `TauCeti.exists_negDef_subspace_finrank_eq_manifoldMorseIndex`: the Morse
  index is attained by a negative-definite tangent subspace.
* `TauCeti.exists_posDef_subspace_finrank_eq_manifoldMorseIndex_neg`: the Morse index of `-f` is
  attained by a positive-definite tangent subspace.

## References

* The strict minimum test is adapted from Giada Franz's formalization in
  `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Manifold/Riemannian/Hessian/SecondDerivativeTest.lean`.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §2.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {x : M}

/-- The **critical Hessian** of a real function `f` at a point `x` of a manifold: the second
derivative at `extChartAt I x x` of the coordinate expression of `f` in the preferred extended
chart, as a bilinear form on the tangent space at `x`.

Like `TauCeti.manifoldMorseIndex`, the definition makes sense at every point and carries no
regularity hypotheses. At a critical point of a `C²` function on a manifold without boundary it is
intrinsic: `TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas` computes it in an arbitrary chart
there. At a noncritical point it depends on the preferred chart, and on a manifold with boundary
or corners it may also depend on the chart inverse outside `range I`. -/
def criticalHessian (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x)

/-- The critical Hessian is the second derivative of the preferred coordinate expression. -/
theorem criticalHessian_def :
    criticalHessian I f x = fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
  (rfl)

/-- On a manifold modelled on a real normed space, the second derivative in the preferred chart is
the critical Hessian. -/
theorem fderiv_fderiv_comp_chartAt_symm {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    {u : N → ℝ} {y : N} (v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ (chartAt E y).symm)) (chartAt E y y) v w =
      criticalHessian 𝓘(ℝ, E) u y v w := by
  have h : fderiv ℝ (fderiv ℝ (u ∘ (chartAt E y).symm)) (chartAt E y y) =
      criticalHessian 𝓘(ℝ, E) u y := by
    rw [criticalHessian_def, TauCeti.extChartAt_model_symm_eq_chartAt_symm,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply]
  -- `criticalHessian` is a form on `TangentSpace 𝓘(ℝ, E) y`, which is `E` by definition.
  exact congr($h v w)

/-- The diagonal of the critical Hessian is the Hessian quadratic form of the preferred coordinate
expression. -/
theorem criticalHessian_apply_self (v : TangentSpace I x) :
    criticalHessian I f x v v =
      hessianQuadraticForm (f ∘ (extChartAt I x).symm) (extChartAt I x x) v :=
  (hessianQuadraticForm_apply (f ∘ (extChartAt I x).symm) (extChartAt I x x) v).symm

/-- The quadratic form of the critical Hessian is the Hessian quadratic form of the preferred
coordinate expression. -/
theorem toQuadraticMap_toBilinForm_criticalHessian :
    (criticalHessian I f x).toBilinForm.toQuadraticMap =
      hessianQuadraticForm (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  QuadraticMap.ext criticalHessian_apply_self

/-- The Morse index is the negative index of inertia of the critical Hessian. -/
theorem manifoldMorseIndex_eq_sigNeg_criticalHessian :
    manifoldMorseIndex I f x = sigNeg (criticalHessian I f x).toBilinForm.toQuadraticMap := by
  rw [manifoldMorseIndex_def, morseIndex_def, toQuadraticMap_toBilinForm_criticalHessian]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

/-- On a finite-dimensional model space, an injective critical Hessian is invertible as a map to
the dual of the tangent space. -/
theorem criticalHessian_isInvertible_of_injective [FiniteDimensional ℝ E]
    (h : Injective (criticalHessian I f x)) : (criticalHessian I f x).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_injective h

/-! ### Matrix and subspace descriptions -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Matrix

section Subspace

variable [FiniteDimensional ℝ E]

end Subspace

section FiniteDimensional

variable [FiniteDimensional ℝ E]

end FiniteDimensional

section Prod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end Prod

/-! ### Boundaryless manifolds: symmetry and chart independence -/

section Boundaryless

variable [I.Boundaryless]

/-- The critical Hessian of a function which is `C²` at `x` is symmetric. -/
theorem criticalHessian_apply_swap (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    criticalHessian I f x v w = criticalHessian I f x w v :=
  hf.contDiffAt_comp_extChartAt_symm.isSymmSndFDerivAt (by simp) v w

/-- A nondegenerate critical point on a boundaryless manifold is a point where the function is
`C²`, its differential vanishes, and its critical Hessian is invertible. -/
theorem isManifoldNondegenerateCriticalPoint_iff_criticalHessian :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧ mvfderiv I f x = 0 ∧ (criticalHessian I f x).IsInvertible := by
  have hsmooth :=
    contMDiffAt_iff_contDiffAt_comp_extChartAt_symm (I := I) (f := f) (x := x) (n := 2)
  rw [isManifoldNondegenerateCriticalPoint_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hcrit, hinv⟩ ↦ ?_⟩
  · have hf := hsmooth.2 h.contDiffAt
    refine ⟨hf, ?_, h.isInvertible⟩
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact h.fderiv_eq_zero
  · refine ⟨hsmooth.1 hf, ?_, hinv⟩
    rwa [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Matrix

/-- At a critical point, differentiating `df(Y)` in a tangent direction computes the critical
Hessian against `Y x`. The derivative of the vector field contributes nothing because `df = 0`.
In particular this expression depends only on the value of `Y` at the point. -/
theorem criticalHessian_apply_eq_mvfderiv [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hcrit : mvfderiv I f x = 0)
    {Y : (y : M) → TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    criticalHessian I f x v (Y x) = mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v := by
  -- In the preferred chart, the field is a differentiable map into the model vector space.
  let ψ := extChartAt I x
  let g := f ∘ ψ.symm
  let V : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I ψ.symm Y (range I)
  have hg : ContDiffAt ℝ 2 g (ψ x) := hf.contDiffAt_comp_extChartAt_symm
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) (ψ x) :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hV : DifferentiableAt ℝ V (ψ x) := hY.differentiableAt_mpullbackWithin_extChartAt_symm
  -- The first-order chain rule identifies the coordinate directional derivative with `df(Y)`.
  have heq : (fun z ↦ fderiv ℝ g z (V z)) =ᶠ[𝓝 (ψ x)]
      (fun y ↦ mvfderiv I f y (Y y)) ∘ ψ.symm := by
    simpa only [g, V, ψ, ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ,
      fderivWithin_univ] using
      eventuallyEq_fderivWithin_chart_apply_mpullbackWithin (U := Y) (f := f)
  -- Differentiating once more leaves only `D²g`: the term involving `DV` is multiplied by `Dg=0`.
  have hzero : fderiv ℝ g (ψ x) = 0 := by
    rwa [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  rw [criticalHessian_def, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, ← heq.fderiv_eq,
    fderiv_clm_apply hDg hV]
  have hVx : V (ψ x) = Y x := VectorField.mpullbackWithin_extChartAt_symm_self Y x
  simp only [hzero, ContinuousLinearMap.zero_comp, zero_add, hVx]
  exact (ContinuousLinearMap.flip_apply (fderiv ℝ (fderiv ℝ g) (ψ x)) v (Y x)).symm

section Tangent

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I 2 M]

end Tangent
section Family

variable {F G S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S] [IsManifold I 1 M]
  {i : S → M} {s : S}

end Family

section Comp

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  {φ : M' → M} {y : M'}

end Comp

section PartialDiffeomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

end PartialDiffeomorph

section Chart

variable {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
  (hx : x ∈ e.source)
include he hx

/-- The transition from the preferred chart at `x` to a chart `e` of the maximal atlas is `C²` at
the chart image of `x`, with the invertible manifold derivative of `e` as its derivative there,
and every preferred coordinate expression factors through it near that point. The coordinate
expression in `e` of a function which is `C²` at `x` is `C²` at the image of that point. -/
private theorem exists_transition :
    ∃ φ : E → E, φ (extChartAt I x x) = e.extend I x ∧ ContDiffAt ℝ 2 φ (extChartAt I x x) ∧
      fderiv ℝ φ (extChartAt I x x) = mvfderiv I (e.extend I) x ∧
      (fderiv ℝ φ (extChartAt I x x)).IsInvertible ∧
      (∀ f : M → ℝ, f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
        (f ∘ (e.extend I).symm) ∘ φ) ∧
      ∀ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f x →
        ContDiffAt ℝ 2 (f ∘ (e.extend I).symm) (φ (extChartAt I x x)) := by
  have hD := (TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := e.extend I)
    (x := x)).symm
  have hφx : (e.extend I ∘ (extChartAt I x).symm) (extChartAt I x x) = e.extend I x := by simp
  refine ⟨e.extend I ∘ (extChartAt I x).symm, hφx, contDiffAt_extend_comp_extChartAt_symm he hx,
    hD, isInvertible_fderiv_extend_comp_extChartAt_symm
      (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx, fun f ↦ ?_,
    fun f hf ↦ hφx ▸ (contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).mp hf⟩
  rw [comp_assoc]
  exact (extend_symm_comp_extend_comp_extChartAt_symm_eventuallyEq hx).fun_comp f |>.symm

/-- **Nondegeneracy in an arbitrary chart.** On a boundaryless manifold, `x` is a nondegenerate
critical point of `f` exactly when the coordinate expression of `f` in any chart `e` of the `C²`
maximal atlas has a nondegenerate critical point at the image of `x`. -/
theorem isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      IsNondegenerateCriticalPoint (f ∘ (e.extend I).symm) (e.extend I x) := by
  have hsmooth := contMDiffAt_iff_contDiffAt_comp_extend_symm (f := f) he hx
  by_cases hf : ContMDiffAt I 𝓘(ℝ) 2 f x
  · obtain ⟨φ, hφx, hφ, -, hinv, hfg, hreg⟩ := exists_transition he hx
    rw [isManifoldNondegenerateCriticalPoint_iff, ← hφx,
      ← isNondegenerateCriticalPoint_comp_iff (hreg f hf) hφ hinv]
    exact ⟨fun h ↦ h.congr_of_eventuallyEq (hfg f), fun h ↦ h.congr_of_eventuallyEq (hfg f).symm⟩
  · exact iff_of_false (fun h ↦ hf h.contMDiffAt) fun h ↦ hf (hsmooth.mpr h.contDiffAt)

end Chart

end Boundaryless

end TauCeti
