/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fredholm/LevelSet/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Regular level sets of a Fredholm map

Let `f : E → F` be a map between Banach spaces which is strictly differentiable at a point `a` of
the level set `{x | f x = c}`, and whose derivative `f'` there is a **surjective Fredholm
operator**. This file shows that the level set is, near `a`, homeomorphic to an open subset of
`ker f'`, a space whose dimension is exactly the Fredholm index of `f'`; and it packages that
local model, when the index is a fixed `n` along the whole level set, as a `ChartedSpace`
structure on `{x | f x = c}` modelled on `Fin n → 𝕜`.

This is the local half of the standard "a moduli space is the zero set of a Fredholm section, and
at a regular point it is a manifold of dimension the index" package (McDuff--Salamon,
*J-holomorphic Curves and Symplectic Topology*, Appendix A.3). The linear half is already available:
`ContinuousLinearMap.IsFredholm` provides the
finite-dimensional, topologically complemented kernel, and
`ContinuousLinearMap.index_of_surjective` identifies its dimension with the index. What is
added here is the nonlinear half, which is Mathlib's implicit function theorem for a map with
surjective derivative and complemented kernel,
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented`, restricted to the level set:
that homeomorphism carries `{x | f x = c}` to the "vertical" slice `{c} × ker f'`, and the chart
below is the resulting homeomorphism of the level set with an open subset of `ker f'`.

Three consequences record that the dimension count is not vacuous, and are stated with Mathlib's
accumulation-point vocabulary `AccPt`. A point where the derivative is injective with closed range
— in particular a regular point of index `0` — is **isolated** in the level set through it, so a
compact piece of such a level set is **finite**: one ingredient in the well-definedness of a
Floer-type differential, which counts index-`0` solutions; making such a count well defined also
needs a separate compactness result placing the counted solutions inside one such piece, which is
not proved here. Where the kernel is nontrivial — in particular at a regular point of nonzero index
— the level set on the contrary accumulates at the point, so a level set is locally the single
point `a` precisely when the index vanishes.

What is proved is exactly a `ChartedSpace` structure, that is, a covering family of local models;
nothing more is claimed. In particular this is *not* the assertion that the level set is a
topological manifold in the usual sense, which would additionally need global hypotheses such as
second countability, and none are assumed here. Smooth compatibility of the charts, under a
`ContDiff` hypothesis on `f`, is `TauCeti.isManifold_levelSet` in
`TauCeti/Analysis/Fredholm/LevelSet/Manifold.lean`; the preferred charts installed below are
already cut down to `TauCeti.levelSetImplicitCoordSource` so that they can be compared smoothly.

## Main declarations

* `TauCeti.levelSetChart`: the chart `{x | f x = c} → ker f'` at a regular point `a`, given by
  projecting `x - a` onto `ker f'` along the chosen complement.
* `TauCeti.exists_mem_nhds_forall_mem_source_and_levelSetChart_mem`: a neighbourhood of the chart
  origin pulls back to a neighbourhood of the base point on which the chart is defined.
* `ContinuousLinearMap.kerModelEquiv`: the identification of `ker f'` with the model space
  `Fin n → 𝕜`, when `ker f'` is finite-dimensional of dimension `n`.
* `TauCeti.levelSetChartModel`: the chart read through that identification.
* `TauCeti.levelSetImplicitCoordSource`: the neighbourhood of a point of the level set to which the
  preferred chart there is cut down.
* `TauCeti.levelSetChartedSpace`: a regular level set on which the index is constantly `n` is a
  charted space modelled on `Fin n → 𝕜`; by
  `ContinuousLinearMap.index_of_surjective` the model dimension is the Fredholm index.
* `TauCeti.not_accPt_levelSet_of_injective_of_isClosed_range` and
  `TauCeti.not_accPt_levelSet_of_index_eq_zero`: a point where the derivative is injective with
  closed range, in particular a regular point of index `0`, is isolated in the level set through
  it.
* `TauCeti.isDiscrete_levelSet_inter_of_injective_of_isClosed_range`,
  `TauCeti.finite_levelSet_inter_of_injective_of_isClosed_range` and
  `TauCeti.finite_levelSet_inter_of_index_eq_zero`: hence such a piece of a level set is discrete,
  and a compact one is finite.
* `TauCeti.accPt_levelSet_of_nontrivial_ker` and `TauCeti.accPt_levelSet_of_index_ne_zero`: where
  the kernel is nontrivial, in particular in nonzero index, the level set accumulates at the
  point.
-/

public section

namespace TauCeti

open Filter Module Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : E → F} {f' : E →L[𝕜] F} {a : E} {c : F}

/-! ### The chart of a level set at a regular point -/

/-- On the level set `{x | f x = c}`, reinserting the constant first coordinate recovers the
implicit-function chart value. -/
private theorem implicit_mk_snd_eq_apply (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) {x : E} (hx : f x = c) :
    (c, (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker x).2) =
      hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker x :=
  Prod.ext (by rw [hf.implicitToOpenPartialHomeomorphOfComplemented_fst hf' hker, hx]) rfl

/-- A point of the slice `{c} × ker f'` in the implicit-function target is the image of a point of
the level set `{x | f x = c}`. -/
private theorem apply_implicit_symm_eq (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) {k : ↥f'.ker}
    (hk : (c, k) ∈ (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target) :
    f ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (c, k)) = c := by
  rw [← hf.implicitToOpenPartialHomeomorphOfComplemented_fst hf' hker,
    (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).right_inv hk]

/-- The chart of the level set `{x | f x = c}` at a point `a` where `f` is strictly differentiable
with surjective derivative `f'` of complemented kernel: it sends `x` to the projection of `x - a`
onto `ker f'` along the complement chosen by `hker`, and is a homeomorphism from a neighbourhood
of `a` in the level set onto an open subset of `ker f'`.

This is Mathlib's implicit-function homeomorphism `x ↦ (f x, proj (x - a))` restricted to the
level set, on which its first component is constantly `c`. -/
noncomputable def levelSetChart (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    OpenPartialHomeomorph ↥{x | f x = c} ↥f'.ker :=
  let Φ := hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker
  Φ.subtypeCoord {x | f x = c} ⟨⟨a, ha⟩⟩ (fun k => (c, k)) Prod.snd
    (apply_implicit_symm_eq hf hf' hker)
    (fun _ hxc => implicit_mk_snd_eq_apply hf hf' hker hxc) (fun _ _ => rfl)
    (continuous_const.prodMk continuous_id) continuous_snd.continuousOn

/-- The source of the chart of a level set is the source of Mathlib's implicit-function
homeomorphism, seen inside the level set. -/
theorem levelSetChart_source (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    (levelSetChart hf hf' hker ha).source =
      Subtype.val ⁻¹' (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).source := by
  unfold levelSetChart
  apply OpenPartialHomeomorph.subtypeCoord_source

/-- The target of the chart of a level set is the slice `{c} × ker f'` of the target of Mathlib's
implicit-function homeomorphism, read in `ker f'`. -/
theorem levelSetChart_target (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    (levelSetChart hf hf' hker ha).target =
      (fun k => (c, k)) ⁻¹'
        (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target := by
  unfold levelSetChart
  apply OpenPartialHomeomorph.subtypeCoord_target

/-- The chart of a level set is computed by the projection onto `ker f'` chosen by `hker`, applied
to `x - a`. -/
theorem levelSetChart_apply (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) (z : ↥{x | f x = c}) :
    levelSetChart hf hf' hker ha z = Classical.choose hker (z.val - a) := by
  calc
    levelSetChart hf hf' hker ha z =
        (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker z.val).2 := by
      unfold levelSetChart
      apply OpenPartialHomeomorph.subtypeCoord_apply
    _ = Classical.choose hker (z.val - a) :=
      congrArg Prod.snd (hf.implicitToOpenPartialHomeomorphOfComplemented_apply hf' hker z.val)

/-- On its target, the inverse of the chart of a level set is the implicit function of `f` at the
constant value `c`: the inverse of Mathlib's implicit-function homeomorphism, read on the slice
`{c} × ker f'`. -/
theorem levelSetChart_symm_apply (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) {k : ↥f'.ker}
    (hk : k ∈ (levelSetChart hf hf' hker ha).target) :
    (((levelSetChart hf hf' hker ha).symm k : ↥{x | f x = c}) : E) =
      (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (c, k) := by
  rw [levelSetChart_target, Set.mem_preimage] at hk
  simp only [levelSetChart]
  apply OpenPartialHomeomorph.coe_subtypeCoord_symm_apply
  exact hk

/-- The chart of a level set is normalised at its base point: it sends `a` to the origin of
`ker f'`. -/
@[simp]
theorem levelSetChart_apply_self (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    levelSetChart hf hf' hker ha ⟨a, ha⟩ = 0 := by
  rw [levelSetChart_apply]
  simp

/-- The base point of the chart of a level set lies in its source. -/
theorem mem_levelSetChart_source (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    (⟨a, ha⟩ : ↥{x | f x = c}) ∈ (levelSetChart hf hf' hker ha).source := by
  rw [levelSetChart_source, Set.mem_preimage]
  exact hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hf' hker

/-- The origin of `ker f'`, the value of the chart at its base point, lies in its target. -/
theorem mem_levelSetChart_target (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    (0 : ↥f'.ker) ∈ (levelSetChart hf hf' hker ha).target :=
  levelSetChart_apply_self hf hf' hker ha ▸
    (levelSetChart hf hf' hker ha).map_source (mem_levelSetChart_source hf hf' hker ha)

/-- The inverse of the chart of a level set is normalised at its base point: it sends the origin
of `ker f'` back to `a`. -/
@[simp]
theorem levelSetChart_symm_zero (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    (levelSetChart hf hf' hker ha).symm 0 = ⟨a, ha⟩ := by
  rw [← levelSetChart_apply_self hf hf' hker ha]
  exact (levelSetChart hf hf' hker ha).left_inv (mem_levelSetChart_source hf hf' hker ha)

/-- A neighbourhood `N` of the chart origin pulls back along the level-set chart to a
neighbourhood `Q` of the base point in the ambient space: every point of the level set in `Q` lies
in the source of the chart, and its chart image lies in `N`. This confines a statement about the
chart, near its origin, to a neighbourhood of the base point itself. -/
theorem exists_mem_nhds_forall_mem_source_and_levelSetChart_mem
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) {N : Set f'.ker}
    (hN : N ∈ 𝓝 (0 : f'.ker)) :
    ∃ Q ∈ 𝓝 a, ∀ w : ↥{z | f z = c}, (w : E) ∈ Q →
      w ∈ (levelSetChart hf hf' hker ha).source ∧ levelSetChart hf hf' hker ha w ∈ N := by
  set Φ := levelSetChart hf hf' hker ha
  have hz0 : (⟨a, ha⟩ : ↥{z | f z = c}) ∈ Φ.source := mem_levelSetChart_source hf hf' hker ha
  have hΦ0 : Φ ⟨a, ha⟩ = 0 := levelSetChart_apply_self hf hf' hker ha
  have hQ' : Φ.source ∩ Φ ⁻¹' N ∈ 𝓝 (⟨a, ha⟩ : ↥{z | f z = c}) :=
    Filter.inter_mem (Φ.open_source.mem_nhds hz0) (Φ.continuousAt hz0 (hΦ0 ▸ hN))
  obtain ⟨Q, hQnhds, hQsub⟩ := (mem_nhds_subtype _ _ _).1 hQ'
  exact ⟨Q, hQnhds, fun w hw ↦ hQsub hw⟩

/-! ### The chart in the model space -/

section Model

variable [CompleteSpace 𝕜]

/-! ### A regular level set of constant index is a charted space -/

variable {D : E → E →L[𝕜] F} {n : ℕ}

/- `mem_levelSetChartAt_source` and `mem_levelSetChartAt_target` are deliberately not `@[simp]`:
the `@[simp]` lemmas `levelSetChartAt_source` and `levelSetChartAt_target` rewrite the set inside
their statements first, so their left-hand sides are not in simp normal form and `simpNF` rejects
the annotation. Membership in the source and target of the preferred chart is discharged by these
lemmas applied directly, or by `simp` through the `levelSetChart` layer. -/

end Model

/-! ### Isolated points, discreteness and accumulation -/

end TauCeti
