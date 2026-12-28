/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/CriticalPoints.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The critical set of a real function on a manifold

The critical set `TauCeti.criticalPoints I f` of a function `f : M → ℝ` is the zero locus of its
vector-valued manifold derivative `mvfderiv I f`, equivalently of `mfderiv I 𝓘(ℝ) f`. On a
boundaryless manifold it is also the set of points `x` at which the coordinate expression of `f`
in the preferred extended chart at `x` has zero Fréchet derivative. That is the criticality test
built into `TauCeti.IsMorseOn`, so a Morse function is exactly a smooth function all of whose
critical points are nondegenerate.

Interior local extrema are critical points, and a function has zero derivative where it is not
differentiable, so every function on a nonempty compact boundaryless manifold has a critical point,
and so does each nonempty compact sublevel of a continuous function. At a boundary point a local
minimum need not be critical, but there is one tangent vector on which the differential at every
regular local minimum is positive, so a nonnegative combination of functions with a regular local
minimum there is regular there too. The critical set of a `C¹`
function is closed, and a nondegenerate critical point is isolated in it, so a Morse function has
finitely many critical points in every compact set; for a proper function bounded below, this
applies to every sublevel set.

Restricting `f` to an open subset `U` keeps exactly the critical points lying in `U`, and the
critical points of a function on a disjoint union `M ⊕ M'` are those of its restrictions to `M` and
`M'`. In dimension zero every point is critical, and every point is a critical point of a constant
function; on a nonempty manifold a constant function is Morse exactly in dimension zero. Replacing
a Morse function `f` by `-f` preserves the critical set and exchanges indices `j` and `dim M - j`.

For critical points in compact bands and critical-band cuts see
`TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band`; for counting critical points in total and by
Morse index see `TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count`.

## Main declarations

* `TauCeti.criticalPoints`: the critical set, with `TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero`,
  on boundaryless manifolds `TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero`,
  on a normed space `TauCeti.mem_criticalPoints_iff_fderiv_eq_zero`, and on the real line
  `TauCeti.mem_criticalPoints_iff_deriv_eq_zero`.
* `TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source` and
  `TauCeti.criticalPoints_inter_extChartAt_source_inter_preimage`: on a boundaryless `C¹`
  manifold, critical points anywhere in the source of a chart are read in that chart.
* `TauCeti.mfderiv_ne_zero_of_apply_eq`: on levels none of which is a critical value, no point is
  critical.
* `TauCeti.criticalPoints_const`: every point is a critical point of a constant function.
* `TauCeti.isMorse_const_iff`: on a nonempty manifold a constant function is Morse exactly in
  dimension zero.
* `TauCeti.criticalPoints_pow`: the only critical point of `y ↦ yᵐ` on the real line, `m ≥ 2`,
  is `0`.
* `TauCeti.isMorseOn_iff_criticalPoints`: Morse functions in terms of the critical set.
* `TauCeti.criticalPoints_comp_subtypeVal`: the critical points of the restriction of `f` to an
  open submanifold `U` are those of `f` in `U`.
* `TauCeti.criticalPoints_sumElim`: on a disjoint union `M ⊕ M'` the critical points are those of
  the two summands together.
* `IsLocalExtr.mem_criticalPoints`, `TauCeti.criticalPoints_nonempty` and
  `TauCeti.exists_mem_criticalPoints_of_isCompact_sublevel`: Fermat's theorem on a manifold and the
  existence of critical points on compact manifolds and in compact sublevels.
* `TauCeti.exists_forall_isLocalMin_mvfderiv_pos`: at every point there is a tangent vector on
  which the differential at every regular local minimum is positive.
* `TauCeti.notMem_criticalPoints_smul_add_smul_of_isLocalMin`: a nonnegative combination of two
  functions with a regular local minimum at `x` has no critical point at `x`.
* `IsMinOn.eq_of_le_of_two_criticalPoints` and `IsMaxOn.eq_of_le_of_two_criticalPoints`: when a
  function has only two critical points with distinct values, its minimum and maximum are unique.
* `TauCeti.finiteDimensional_of_isCompact_sublevel`: a nonempty compact sublevel of a regular
  value forces the model space to be finite dimensional.
* `TauCeti.isClosed_criticalPoints` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints`: the critical
  set of a `C¹` function is closed, and nondegenerate critical points are isolated in it.
* `TauCeti.eventually_isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints`: near a
  regular point or a nondegenerate critical point of a function which is `C¹` there, every
  critical point is nondegenerate.
* `TauCeti.IsMorseOn.exists_isOpen_superset`: on a boundaryless manifold, a function which is
  smooth near a set and Morse on it is Morse on an open neighbourhood of it.
* `TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`: the critical points of a Morse function
  are isolated.
* `TauCeti.finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint`: a `C¹`
  function has finitely many critical points in a compact set where they are all nondegenerate.
* `TauCeti.IsMorse.finite_criticalPoints_inter` and
  `TauCeti.IsMorse.finite_criticalPoints_inter_preimage_Iic`: finiteness on compact sets and on
  sublevel sets of proper functions bounded below.
* `TauCeti.IsMorse.finite_setOf_mfderiv_eq_zero`: on a compact manifold, the zeros of the
  manifold derivative of a Morse function are finite.
* `TauCeti.IsMorse.exists_countable_dense_forall_apply_notMem`: on a compact manifold, a Morse
  function has a countable dense set of levels containing no critical point.
* `TauCeti.IsMorse.exists_lt_lt_forall_mem_Ioo`: on a compact manifold, for `a < b` there are
  levels `a < c₂ < c₁ < b` such that every critical value strictly between `a` and `b` lies
  strictly between `c₂` and `c₁`.
* `TauCeti.IsMorse.exists_lt_forall_mem_Ioo_of_Ioo_subset_closure_range`: the same with the two
  levels taken from a family of levels dense in `(a, b)`.
* `TauCeti.IsMorse.exists_lt_forall_lt` and `TauCeti.IsMorse.exists_gt_forall_gt`: on a compact
  manifold, below (respectively above) any value there is a level separating it from the critical
  values below (respectively above) it.
* `TauCeti.forall_manifoldMorseIndex_ne_add_one_of_even`: if every critical point has even index,
  no two critical points have indices differing by one.
* `TauCeti.IsMorse.criticalPointsIndexNegEquiv`: the critical points of `-f` of index `j` are those
  of `f` of index `dim M - j`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963, §2.
-/

public section

open Function Set Filter Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {s : Set M} {x : M}

variable (I) in
/-- The **critical set** of a real-valued function on a manifold: the points where its manifold
derivative vanishes. No regularity is assumed; at a point where `f` is not differentiable the
manifold derivative is zero by convention, so such a point is critical. -/
def criticalPoints (f : M → ℝ) : Set M := {x | mvfderiv I f x = 0}

/-- A point is critical when the vector-valued manifold derivative vanishes there. -/
@[simp]
theorem mem_criticalPoints : x ∈ criticalPoints I f ↔ mvfderiv I f x = 0 := Iff.rfl

/-- Whether `x` is a critical point of `f` depends only on the germ of `f` at `x`. -/
theorem _root_.Filter.EventuallyEq.mem_criticalPoints_iff {f₁ f₂ : M → ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) : x ∈ criticalPoints I f₁ ↔ x ∈ criticalPoints I f₂ := by
  rw [mem_criticalPoints, mem_criticalPoints, h.mvfderiv_eq]

/-- A point is critical exactly when the manifold derivative `mfderiv I 𝓘(ℝ) f` vanishes there. -/
theorem mem_criticalPoints_iff_mfderiv_eq_zero :
    x ∈ criticalPoints I f ↔ mfderiv I 𝓘(ℝ) f x = 0 := mvfderiv_eq_zero_iff

/-- A point is regular for a real-valued function exactly when it is not critical. -/
theorem isRegularPoint_iff_notMem_criticalPoints :
    IsRegularPoint I 𝓘(ℝ) f x ↔ x ∉ criticalPoints I f := by
  rw [isRegularPoint_iff_mvfderiv_ne_zero, mem_criticalPoints]

/-- A scalar value is regular exactly when it is not the value of a critical point. -/
theorem isRegularValue_iff_notMem_image_criticalPoints {c : ℝ} :
    IsRegularValue I 𝓘(ℝ) f c ↔ c ∉ f '' criticalPoints I f := by
  simp only [isRegularValue_iff, isRegularPoint_iff_notMem_criticalPoints, mem_image,
    not_exists, not_and]
  tauto

/-! ### Composition with a local diffeomorphism -/

section LocalDiffeomorph

variable {F G M' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M'] [ChartedSpace G M'] {n : WithTop ℕ∞}
  {π : M → M'}

/-- **Criticality under a local diffeomorphism.** If `π` is a `C^n` local diffeomorphism at `x`
with `1 ≤ n`, then `x` is a critical point of `f ∘ π` exactly when `π x` is a critical point of
`f`. -/
theorem _root_.IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff
    (hπ : IsLocalDiffeomorphAt I J n π x) (hn : 1 ≤ n) {f : M' → ℝ} :
    x ∈ criticalPoints I (f ∘ π) ↔ π x ∈ criticalPoints J f := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  simp only [mem_criticalPoints_iff_mfderiv_eq_zero]
  by_cases hf : MDifferentiableAt J 𝓘(ℝ) f (π x)
  · -- The differential of `π` at `x` is invertible, so it can be cancelled in the chain rule.
    rw [mfderiv_comp x hf (hπ.mdifferentiableAt hn0)]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_,
      fun h ↦ by rw [h, ContinuousLinearMap.zero_comp]⟩
    have := congr($h ((hπ.mfderivToContinuousLinearEquiv hn0).symm v))
    rwa [ContinuousLinearMap.comp_apply, ← hπ.mfderivToContinuousLinearEquiv_coe hn0,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this
  -- Near `π x`, `f` is `f ∘ π` after a local inverse of `π`, so `f ∘ π` is not differentiable at
  -- `x` either, and both derivatives vanish by convention.
  have hfπ : ¬MDifferentiableAt I 𝓘(ℝ) (f ∘ π) x := (hπ.mdifferentiableAt_comp_iff hn0).not.mpr hf
  simp only [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hfπ]

end LocalDiffeomorph

/-! ### Restriction to an open submanifold -/

/-- A point of an open submanifold `U` is a critical point of the restriction of `f` to `U` exactly
when it is a critical point of `f`. -/
theorem mem_criticalPoints_comp_subtypeVal {U : Opens M} {x : U} :
    x ∈ criticalPoints I (f ∘ Subtype.val : U → ℝ) ↔ (x : M) ∈ criticalPoints I f :=
  (isLocalDiffeomorph_subtype_val (I := I) (n := 1) x).mem_criticalPoints_comp_iff le_rfl

/-! ### Disjoint unions -/

section Sum

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {g : M' → ℝ}

end Sum

/-! ### Critical points read in the preferred chart -/

section Chart

variable [IsManifold I 1 M]

/-- In the source of the preferred extended chart at `x`, critical points of `f` are the points
whose chart images are critical points of the coordinate expression of `f`, wherever that
coordinate expression is differentiable. -/
private theorem mem_criticalPoints_iff_of_mem_extChartAt_source {y : M}
    (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    y ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.trans
    (mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hy hg)

/-- **A nondegenerate critical point is isolated** among the critical points of `f`. -/
theorem IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints
    (h : IsManifoldNondegenerateCriticalPoint I f x) : ∀ᶠ y in 𝓝[≠] x, y ∉ criticalPoints I f := by
  set ψ := extChartAt I x
  have h' := (isManifoldNondegenerateCriticalPoint_iff I).1 h
  -- The chart is injective near `x`, so it sends punctured neighbourhoods of `x` into punctured
  -- neighbourhoods of `ψ x`, where the coordinate expression has nonzero derivative.
  have hsource : ψ.source ∈ 𝓝[≠] x := nhdsWithin_le_nhds (extChartAt_source_mem_nhds x)
  have htend : Tendsto ψ (𝓝[≠] x) (𝓝[≠] (ψ x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_extChartAt x).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hsource, self_mem_nhdsWithin] with y hy hyx
    exact mem_compl_singleton_iff.2 fun hψ ↦ hyx (ψ.injOn hy (mem_extChartAt_source x) hψ)
  have hdiff : ∀ᶠ v in 𝓝[≠] (ψ x), DifferentiableAt ℝ (f ∘ ψ.symm) v :=
    nhdsWithin_le_nhds ((h'.contDiffAt.eventually (by simp)).mono fun v hv ↦
      hv.differentiableAt (by simp))
  filter_upwards [htend.eventually h'.eventually_fderiv_ne_zero, htend.eventually hdiff,
    hsource] with y hy0 hyd hy
  rwa [mem_criticalPoints_iff_of_mem_extChartAt_source hy hyd]

end Chart

/-- Where the coordinate expression of `f` in the preferred extended chart at `x` is differentiable,
`x` is a critical point exactly when that expression has zero Fréchet derivative. No boundary
hypothesis is needed: `range I` is uniquely differentiable, so the derivative within it is the
Fréchet derivative. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
    (hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := by
    rw [mdifferentiableAt_iff]
    refine ⟨(hg.continuousAt.comp (continuousAt_extChartAt x)).congr
      (comp_extChartAt_symm_comp_extChartAt_eventuallyEq f x), ?_⟩
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using hg.differentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  rw [mem_criticalPoints, hf.mvfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  rw [hg.fderivWithin hu]
  -- The two sides differ only in reading the zero map on the tangent space or on `E`.
  exact Iff.rfl

/-- At a critical point, the coordinate expression of `f` in the preferred extended chart has zero
Fréchet derivative. No boundary hypothesis is needed: where the expression is not differentiable
the Fréchet derivative is zero by convention. -/
theorem fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints (hx : x ∈ criticalPoints I f) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  by_cases hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
  · exact (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt hg).1 hx
  · exact fderiv_zero_of_not_differentiableAt hg

/-- **Fermat's theorem on a manifold.** An interior local extremum is a critical point.
No differentiability or atlas regularity assumption is required. -/
theorem _root_.IsLocalExtr.mem_criticalPoints (h : IsLocalExtr f x) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I f := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · have hg : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      have hd := ((mdifferentiableAt_iff f x).mp hf).2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp] at hd
      exact hd.differentiableAt (range_mem_nhds_isInteriorPoint hx)
    exact (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt hg).2
      (h.comp_extChartAt_symm (I := I)).fderiv_eq_zero
  · exact mem_criticalPoints_iff_mfderiv_eq_zero.2 (mfderiv_zero_of_not_mdifferentiableAt hf)

/-- Every critical point in `s` of a function which is Morse on `s` is nondegenerate. -/
theorem IsMorseOn.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (h : IsMorseOn I f s) (hs : x ∈ s) (hx : x ∈ criticalPoints I f) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  (isMorseOn_iff.1 h).2 x hs (fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hx)

/-- Every critical point of a Morse function is nondegenerate. -/
theorem IsMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (h : IsMorse I f)
    (hx : x ∈ criticalPoints I f) : IsManifoldNondegenerateCriticalPoint I f x :=
  (isMorseOn_univ.2 h).isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (mem_univ x) hx

/-- An extremum of `f` on a neighbourhood of an interior point `x` is a critical point. -/
theorem _root_.IsExtrOn.mem_criticalPoints {s : Set M} (h : IsExtrOn f s x)
    (hx : I.IsInteriorPoint x) (hs : s ∈ 𝓝 x := by simp) : x ∈ criticalPoints I f :=
  (h.isLocalExtr hs).mem_criticalPoints hx

/-- A minimum of `f` on a neighbourhood of an interior point `x` is a critical point. -/
theorem _root_.IsMinOn.mem_criticalPoints {s : Set M} (h : IsMinOn f s x)
    (hx : I.IsInteriorPoint x) (hs : s ∈ 𝓝 x := by simp) : x ∈ criticalPoints I f :=
  h.isExtrOn.mem_criticalPoints hx hs

/-! ### Local minima at boundary points -/

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless manifold, `x` is a critical point of `f` exactly when the coordinate
expression of `f` in the preferred extended chart at `x` has zero Fréchet derivative there. No
regularity of `f` is needed: where `f` is not differentiable, neither derivative is. -/
theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero :
    x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · rw [mem_criticalPoints, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    -- The two sides differ only in reading the zero map on the tangent space or on `E`.
    exact Iff.rfl
  · rw [mem_criticalPoints_iff_mfderiv_eq_zero, mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt
        (mt mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.2 hf)]
    simp only

/-- A function is Morse on `s` exactly when it is smooth on `s` and each of its critical points in
`s` is nondegenerate. -/
theorem isMorseOn_iff_criticalPoints :
    IsMorseOn I f s ↔
      ContMDiffOn I 𝓘(ℝ) ∞ f s ∧
        ∀ x ∈ s, x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x := by
  simp only [isMorseOn_iff, mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]

/-- A function on a boundaryless manifold has a critical point in each nonempty compact sublevel
`{f ≤ t}` on which it is continuous, for instance a point where it attains its minimum. -/
theorem exists_mem_criticalPoints_of_isCompact_sublevel {t : ℝ}
    (hf : ContinuousOn f {x | f x ≤ t}) (hK : IsCompact {x | f x ≤ t})
    (hne : {x | f x ≤ t}.Nonempty) : ∃ x ∈ criticalPoints I f, f x ≤ t := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
  -- Points outside the sublevel have values above `t ≥ f x`, so `x` is a global minimum.
  have hglobal : IsMinOn f univ x := fun y _ ↦
    (le_or_gt (f y) t).elim (fun hy ↦ hmin hy) fun hy ↦ (hx.trans hy.le : f x ≤ f y)
  exact ⟨x, hglobal.mem_criticalPoints BoundarylessManifold.isInteriorPoint, hx⟩

/-- **A nonempty compact regular sublevel forces the model space to be finite dimensional.** If
`f` is continuous, the sublevel `{f ≤ b}` is compact and nonempty, and `b` is a regular value, then
`E` is finite dimensional. -/
theorem finiteDimensional_of_isCompact_sublevel [T2Space M] {b : ℝ} (hf : Continuous f)
    (hcompact : IsCompact {x | f x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) f b)
    [hK : Nonempty {x | f x ≤ b}] : FiniteDimensional ℝ E := by
  obtain ⟨x₀, hcrit, hx₀b⟩ := exists_mem_criticalPoints_of_isCompact_sublevel (I := I)
    hf.continuousOn hcompact (Set.nonempty_coe_sort.1 hK)
  -- A critical point cannot have the regular value `b`, so it lies strictly below `b`.
  have hlt : f x₀ < b := hx₀b.lt_of_ne fun heq ↦
    isRegularValue_iff_notMem_image_criticalPoints.1 hb ⟨x₀, hcrit, heq⟩
  let U : TopologicalSpace.Opens M := ⟨{x | f x < b}, isOpen_lt hf continuous_const⟩
  have : Nonempty U := ⟨⟨x₀, hlt⟩⟩
  have : CompactSpace {x | f x ≤ b} := isCompact_iff_compactSpace.1 hcompact
  have : LocallyCompactSpace U :=
    (Topology.IsOpenEmbedding.inclusion (s := (U : Set M)) (t := {x | f x ≤ b})
      -- A point of `U` lies in `{f < b}`: the underlying set of the `Opens` structure `U` is
      -- `{x | f x < b}`, and membership in it is the strict inequality by definition.
      (fun x hx ↦ by
        have hlt : f x < b := hx
        simpa using hlt.le)
      (U.isOpen.preimage continuous_subtypeVal)).locallyCompactSpace
  exact FiniteDimensional.of_locallyCompact_manifold U I

end Boundaryless

/-! ### Closedness, isolation and finiteness -/

section IsManifold

variable [IsManifold I 1 M]

/-- The critical set of a `C¹` function is closed. -/
theorem isClosed_criticalPoints (hf : ContMDiff I 𝓘(ℝ) 1 f) : IsClosed (criticalPoints I f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  set ψ := extChartAt I x
  -- In the chart at `x` the derivative of the coordinate expression is continuous on the chart
  -- target, so its nonvanishing locus pulls back to an open neighbourhood of `x` free of critical
  -- points.
  have hg : ContDiffOn ℝ 1 (f ∘ ψ.symm) ψ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hcrit : ∀ y ∈ ψ.source,
      y ∈ criticalPoints I f ↔ fderivWithin ℝ (f ∘ ψ.symm) ψ.target (ψ y) = 0 := by
    intro y hy
    have hyt : ψ y ∈ ψ.target := ψ.map_source hy
    rw [mem_criticalPoints_iff_mfderiv_eq_zero,
      ← fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hyt)
        (I.uniqueDiffOn _ (extChartAt_target_subset_range x hyt))
        ((hg _ hyt).differentiableWithinAt one_ne_zero),
      TauCeti.fderivWithin_comp_extChartAt_symm x hy]
    -- The change of tangent coordinates is invertible, so it can be cancelled.
    have hsurj : ∀ w, tangentCoordChange I x y y (tangentCoordChange I y x y w) = w := fun w ↦ by
      rw [tangentCoordChange_comp (w := y) ⟨⟨mem_extChartAt_source y, hy⟩,
        mem_extChartAt_source y⟩, tangentCoordChange_self (mem_extChartAt_source y)]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun w ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
    · exact congr($h (tangentCoordChange I x y y w))
    have := congr($h (tangentCoordChange I y x y w))
    exact ((congrArg (mfderiv I 𝓘(ℝ) f y) (hsurj w).symm).trans this).trans rfl
  refine ⟨ψ.source ∩ (fun y ↦ fderivWithin ℝ (f ∘ ψ.symm) ψ.target (ψ y)) ⁻¹' {0}ᶜ, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hy0⟩ hyc
    exact hy0 ((hcrit y hy).1 hyc)
  · exact ((hg.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target x) le_rfl).comp
      (continuousOn_extChartAt x) fun y hy ↦ ψ.map_source hy).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_compl_singleton
  · exact ⟨mem_extChartAt_source x, fun h0 ↦ hx ((hcrit x (mem_extChartAt_source x)).2 h0)⟩

/-- **Nondegenerate critical points in a compact set are finite in number.** If every critical
point of a `C¹` function `f` in a compact set `K` is nondegenerate, then `K` contains only finitely
many critical points of `f`. Nothing is assumed about the critical points outside `K`. -/
theorem finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {K : Set M} (hK : IsCompact K)
    (hnd : ∀ x ∈ criticalPoints I f ∩ K, IsManifoldNondegenerateCriticalPoint I f x) :
    (criticalPoints I f ∩ K).Finite := by
  refine (hK.inter_left (isClosed_criticalPoints hf)).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rw [inf_principal_eq_bot]
  filter_upwards [(hnd x hx).eventually_notMem_criticalPoints] with y hy using fun h ↦ hy h.1

/-- **A Morse function has finitely many critical points in each compact set.** -/
theorem IsMorse.finite_criticalPoints_inter (hf : IsMorse I f) {K : Set M} (hK : IsCompact K) :
    (criticalPoints I f ∩ K).Finite :=
  finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
    (hf.contMDiff.of_le (by simp)) hK
    fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx.1

/-- A Morse function whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 ≤ δ`, has finitely
many critical points on the level `f⁻¹(c)`. -/
theorem IsMorse.finite_criticalPoints_inter_level (hf : IsMorse I f) {c δ : ℝ} (hδ : 0 ≤ δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) : (criticalPoints I f ∩ f ⁻¹' {c}).Finite :=
  (hf.finite_criticalPoints_inter hcompact).subset
    (inter_subset_inter_right _ (preimage_mono (by simp [hδ])))

/-- **Isolation of a nondegenerate critical point.** If `x` is either a regular point or a
nondegenerate critical point of a function `f` which is `C¹` at `x`, then no critical point of `f`
other than `x` lies near `x`: a regular point has a neighbourhood free of critical points, and a
nondegenerate critical point is isolated among the critical points. -/
theorem eventually_eq_of_mem_criticalPoints (hf : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hx : x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x) :
    ∀ᶠ y in 𝓝 x, y ∈ criticalPoints I f → y = x := by
  by_cases hxc : x ∈ criticalPoints I f
  · filter_upwards [eventually_nhdsWithin_iff.1 (hx hxc).eventually_notMem_criticalPoints]
      with y hy hyc
    by_contra hyx
    exact hy hyx hyc
  · filter_upwards [(isRegularPoint_iff_notMem_criticalPoints.2 hxc).eventually_isRegularPoint hf
      le_rfl] with y hy hyc
    exact (isRegularPoint_iff_notMem_criticalPoints.1 hy hyc).elim

/-- **Nondegeneracy of critical points spreads to a neighbourhood.** If a point `x` is either a
regular point or a nondegenerate critical point of a function `f` which is `C¹` at `x`, then every
critical point of `f` near `x` is nondegenerate. -/
theorem eventually_isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hx : x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x) :
    ∀ᶠ y in 𝓝 x, y ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f y := by
  filter_upwards [eventually_eq_of_mem_criticalPoints hf hx] with y hy hyc
  obtain rfl := hy hyc
  exact hx hyc

/-- **A function which is Morse on a set is Morse on an open neighbourhood of it.** On a
boundaryless manifold, a function which is smooth near `s` and Morse on `s` is Morse on an open set
containing `s`, since near a regular point or a nondegenerate critical point every critical point
is nondegenerate. -/
theorem IsMorseOn.exists_isOpen_superset [I.Boundaryless]
    (hf : ∀ᶠ y in 𝓝ˢ s, ContMDiffAt I 𝓘(ℝ) ∞ f y) (h : IsMorseOn I f s) :
    ∃ V, IsOpen V ∧ s ⊆ V ∧ IsMorseOn I f V := by
  let P : M → Prop := fun x ↦
    ContMDiffAt I 𝓘(ℝ) ∞ f x ∧ (x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x)
  refine ⟨{x | ∀ᶠ y in 𝓝 x, P y}, isOpen_setOfPred_eventually_nhds, fun x hx ↦ ?_,
    isMorseOn_iff_criticalPoints.2
      ⟨fun x hx ↦ (hx.self_of_nhds).1.contMDiffWithinAt, fun x hx ↦ (hx.self_of_nhds).2⟩⟩
  have hfx := eventually_nhdsSet_iff_forall.1 hf x hx
  filter_upwards [hfx,
    eventually_isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (hfx.self_of_nhds.of_le (by simp))
      (h.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx)] with y hy hy'
  exact ⟨hy, hy'⟩

omit [IsManifold I 1 M] in
/-- If only finitely many critical points lie in `S`, then only finitely many pairs of an index `m`
and a critical point of index `m` in `S` exist. -/
theorem finite_sigma_criticalPoints_inter {S : Set M} (hS : (criticalPoints I f ∩ S).Finite) :
    Finite (Σ m, ↥{x ∈ criticalPoints I f ∩ S | manifoldMorseIndex I f x = m}) :=
  have := hS.to_subtype
  .of_injective (fun x ↦ (⟨x.2, x.2.property.1⟩ : ↥(criticalPoints I f ∩ S)))
    fun ⟨_, _, hx⟩ ⟨_, _, hy⟩ hxy ↦ by
      cases Subtype.ext_iff.1 hxy
      cases hx.2.symm.trans hy.2
      rfl

omit [IsManifold I 1 M] in
/-- If `f` has only finitely many critical points, then only finitely many pairs of an index `m`
and a critical point of index `m` exist. -/
theorem finite_sigma_criticalPoints (h : (criticalPoints I f).Finite) :
    Finite (Σ m, ↥{x ∈ criticalPoints I f | manifoldMorseIndex I f x = m}) :=
  have := finite_sigma_criticalPoints_inter (I := I) (f := f) (S := univ) (by simpa using h)
  .of_equiv (Σ m, ↥{x ∈ criticalPoints I f ∩ univ | manifoldMorseIndex I f x = m})
    (Equiv.sigmaCongrRight fun _ ↦ Set.equivOfEq (by simp))

/-- A Morse function on a compact manifold has finitely many critical points. -/
theorem IsMorse.finite_criticalPoints [CompactSpace M] (hf : IsMorse I f) :
    (criticalPoints I f).Finite := by simpa using hf.finite_criticalPoints_inter isCompact_univ

end IsManifold

/-! ### Morse indices on the critical set -/

end TauCeti
