/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Subbundle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Subbundle
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Notation
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.QuotientRange
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
public import TauCeti.LinearAlgebra.Dimension.Submodule
import Mathlib.Topology.Sets.OpenCover
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Subbundles spanned by smooth local frames, and subbundle inclusions

Let `𝕜 → 𝕜'` be a normed field extension, and let `E` be a `C^n` bundle over a `𝕜`-manifold
`B`, with compatible `𝕜`- and `𝕜'`-vector bundle structures on the same atlas and model fibre
`F`. Let `V` assign to every point `x` a `𝕜'`-subspace `V x` of the fibre `E x`. A continuous
local frame `X` of `V` on an open
set `U` gives the local trivialization `TauCeti.IsSubbundleFrameOn.trivialization` of `V`, which
sends a vector of `V y` to its coordinates in the basis `X · y`; with the subspace topology, these
trivializations make `V` a topological vector bundle. This file shows that when the sections
`X i` are `C^n`, the coordinate changes between such trivializations are `C^n`. This is the
compatibility condition for the trivializations of `C^n` local frames to form a `C^n` vector
bundle structure on `V`, a `C^n` subbundle of `E`. When `V` has `C^n` local frames of a fixed
finite size near every point (`TauCeti.HasLocalContMDiffSubbundleFrames`), the atlas of all their
trivializations is such a structure
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). The distributions of a
manifold (`TauCeti.IsContMDiffDistribution.contMDiffVectorBundle`) and conormal bundles
(`TauCeti.CotangentBundle.conormalContMDiffVectorBundle`) are instances.

Read in a trivialization of `E` near a point `y₀`, a `C^n` frame `X` becomes a `C^n` family of
injective operators `A_X y : (𝕜')ᵏ →L[𝕜'] F`, namely `c ↦ ∑ i, c i • X i y`
(`TauCeti.IsSubbundleFrameOn.contMDiffAt_trivOperator`). Such a family has `C^n` left inverses
near `y₀` (`ContMDiffAt.exists_contMDiffAt_leftInverse`), and the coordinate change from the frame
`X` to a second frame `Y` is `L_Y y ∘ A_X y` for a `𝕜'`-linear left inverse `L_Y y` of
`A_Y y`. All smoothness is over the ground field `𝕜`. The finite-frame coordinate argument uses
`IsRCLikeNormedField 𝕜'` for Hahn–Banach splitting; it requires no finite rank of the ambient
fibre. In particular it applies to complex subbundles of real-smooth complex vector bundles
without assuming an ambient global trivialization. The native subspace topology, frame
trivializations and coordinate changes are unchanged.

Conversely, whenever a family of subspaces `V x ⊆ E (f x)` along `f : B' → B` carries a `C^n`
vector bundle structure with finite-dimensional model fibre `F'` inside a finite-dimensional model
fibre `F` and its canonical inclusion into `TotalSpace F E` is `C^n`, that inclusion has the
immersion normal form: over the same base `B` with no boundarylessness hypothesis
(`TauCeti.isImmersion_totalSpace_subbundle`, `TauCeti.isSmoothEmbedding_totalSpace_subbundle`), and
along an embedding `f : B' → B` of a boundaryless manifold `B'` into an arbitrary manifold `B`
(`TauCeti.isImmersion_lift_totalSpace_subbundle`,
`TauCeti.isSmoothEmbedding_lift_totalSpace_subbundle`). In bundle trivializations the fibrewise
inclusion is a `C^n` family of split injections `A x : F' →L[𝕜] F`; adjoining a fixed complement
`Q` produces a local `C^n` trivialization diffeomorphism straightening `V` to `F' × {0}`.

## Main results

* `TauCeti.IsSubbundleFrameOn.contMDiffAt_trivOperator`: `C^n` sections of `E`, read in a
  trivialization of `E`, form a `C^n` family of operators.
* `TauCeti.IsSubbundleFrameOn.contMDiffOn_coordChangeL`: the coordinate changes between the
  trivializations of two `C^n` local frames of `V` are `C^n` on the intersection of their domains.
* `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`: **smooth local frame
  criterion**: a family of subspaces with `C^n` local frames of a fixed finite size near every
  point is a `C^n` subbundle of `E`.
* `TauCeti.exists_isSubbundleFrameOn_map_synthesisMap`: a `C^n` family of orthogonal projections
  of a coefficient space, synthesized against `C^n` linearly independent sections, gives `C^n`
  local frames of the image subspaces.
* `Bundle.Trivialization.exists_isSubbundleFrameOn_map_symmₗ`: the ranges of a `C^n` family of
  operators of constant rank on the model fibre, read through a trivialization, have `C^n` local
  frames.
* `TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range`: the ranges of a `C^n`
  fibrewise linear map of constant rank from a `C^n` vector bundle to a vector bundle of finite
  rank have `C^n` local frames.
* `TauCeti.IsSubbundleFrameOn.contMDiffAt_totalSpace_subbundle`: the canonical inclusion of a
  frame-trivialized `C^n` subbundle into `TotalSpace F E` is `C^n`.
* `TauCeti.isImmersion_totalSpace_subbundle`, `TauCeti.isSmoothEmbedding_totalSpace_subbundle`:
  a `C^n` vector subbundle over `B` whose canonical inclusion into `TotalSpace F E` is `C^n` is
  immersed (and, with the subspace topology, `C^n`-embedded) in `TotalSpace F E`.
* `TauCeti.isImmersion_lift_totalSpace_subbundle`,
  `TauCeti.isSmoothEmbedding_lift_totalSpace_subbundle`: the same for a `C^n` subbundle of `f *ᵖ E`
  lifted into `TotalSpace F E` along an embedding `f : B' → B` of a boundaryless manifold `B'`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 10.32
  and Proposition 10.34.
-/

public section

noncomputable section

open Set Filter Function Bundle Topology Module Manifold
open scoped Manifold ContDiff

namespace TauCeti.IsSubbundleFrameOn

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  {ι : Type*} [Fintype ι]

/-- A family of sections `X i` of `E` that are `C^n` at `y`, read in the trivialization of `E` at
any point `y₀` whose base set contains `y`, is an operator `c ↦ ∑ i, c i • X i` depending `C^n`
over `𝕜` on the base point at `y`, retaining its `𝕜'`-linear coefficients. -/
theorem contMDiffAt_trivOperator {X : ι → Π x, E x} {y₀ y : B}
    (hX : ∀ i, CMDiffAt n (T% (X i)) y) (hy : y ∈ (trivializationAt F E y₀).baseSet) :
    ContMDiffAt IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] F) n (trivOperator 𝕜' F X y₀) y := by
  have h (i : ι) := ((trivializationAt F E y₀).contMDiffAt_section_iff hy).mp (hX i)
  rw [funext (trivOperator_eq_sum (𝕜 := 𝕜') (F := F) (X := X) y₀)]
  exact contMDiffAt_finsetSum fun i _ ↦ ((ContinuousLinearMap.smulRightL 𝕜' 𝕜' 𝕜' (ι → 𝕜') F
    (ContinuousLinearMap.proj i)).restrictScalars 𝕜 |>.contDiff.contDiffAt).comp_contMDiffAt (h i)

variable [∀ x, Module 𝕜' (E x)] [VectorBundle 𝕜' F E]
  {V : Π x, Submodule 𝕜' (E x)} [IsRCLikeNormedField 𝕜']

/-- **Coordinate changes between `C^n` local frames are `C^n`.** If `X` and `Y` are local frames
of `V` on open sets `U` and `U'` whose sections are `C^n`, then the coordinate change from the
trivialization of `X` to that of `Y` is a `C^n` family of `𝕜'`-linear operators over the ground
field `𝕜` on `U ∩ U'`. The finite frame may span a subspace of an infinite-dimensional ambient
fibre. -/
theorem contMDiffOn_coordChangeL {X Y : ι → Π x, E x} {U U' : Set B}
    (hX : IsSubbundleFrameOn F V X U) (hU : IsOpen U) (hXn : ∀ i, CMDiff[U] n (T% (X i)))
    (hY : IsSubbundleFrameOn F V Y U') (hU' : IsOpen U') (hYn : ∀ i, CMDiff[U'] n (T% (Y i))) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    ContMDiffOn IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] ι → 𝕜') n
      (fun y ↦ ((hX.trivialization hU).coordChangeL 𝕜' (hY.trivialization hU') y :
        (ι → 𝕜') →L[𝕜'] ι → 𝕜')) (U ∩ U') := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  have : CompleteSpace 𝕜' := by
    let := IsRCLikeNormedField.rclike 𝕜'
    infer_instance
  intro y₀ hy₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hy₀e := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) y₀
  have hAX := contMDiffAt_trivOperator (𝕜 := 𝕜) (𝕜' := 𝕜') (y₀ := y₀)
    (fun i ↦ (hXn i).contMDiffAt (hU.mem_nhds hy₀.1)) hy₀e
  have hAY := contMDiffAt_trivOperator (𝕜 := 𝕜) (𝕜' := 𝕜') (y₀ := y₀)
    (fun i ↦ (hYn i).contMDiffAt (hU'.mem_nhds hy₀.2)) hy₀e
  -- Coordinates in `Y` are recovered from the vector read in the trivialization of `E` by a
  -- `C^n` left inverse of the frame operator of `Y`.
  obtain ⟨L, hL, hLinv⟩ := hAY.exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain (hY.injective_trivOperator hy₀.2))
  have hcomp : ContMDiffAt IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] ι → 𝕜') n
      (fun y ↦ (L y).comp (trivOperator 𝕜' F X y₀ y)) y₀ :=
    ((ContinuousLinearMap.compL 𝕜' (ι → 𝕜') F (ι → 𝕜')).bilinearRestrictScalars 𝕜 𝕜)
      |>.isBoundedBilinearMap.contDiff.comp_contMDiffAt (hL.prodMk_space hAX)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hLinv, (hU.inter hU').mem_nhds hy₀,
    (trivializationAt F E y₀).open_baseSet.mem_nhds hy₀e] with y hyL hy hye
  ext1 c
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    (hX.trivialization hU).coordChangeL_apply' (R := 𝕜') (hY.trivialization hU')
      (by simpa only [trivialization_baseSet] using hy),
    trivialization_symm_apply hX hU (q := (y, c)) hy.1]
  rw [trivialization_apply hY hU' (p := TotalSpace.mk' (ι → 𝕜') (E := fun x ↦ V x) y _) hy.2]
  -- The coordinates `d` of the vector in `Y` and its coordinates `c` in `X` describe the same
  -- vector of `E y`, so the frame operators of `Y` and of `X` send them to the same point.
  set d := (hY.basis hy.2).equivFun ((hX.basis hy.1).equivFun.symm c)
  have hd : ∑ i, d i • Y i y = ∑ i, c i • X i y := by
    rw [← coe_basis_equivFun_symm hY hy.2, ← coe_basis_equivFun_symm hX hy.1,
      LinearEquiv.symm_apply_apply]
  rw [← hyL d, trivOperator_apply hye, trivOperator_apply hye, hd]

variable [∀ x, IsScalarTower 𝕜 𝕜' (E x)]

/-- **The canonical inclusion of a frame-trivialized subbundle is `C^n`.** At any point `p` in the
domain `U` of a `C^n` local frame `X` whose trivialization belongs to the bundle atlas of `V`, the
canonical inclusion `(x, v) ↦ (x, ↑v)` from `TotalSpace (ι → 𝕜') (fun x ↦ V x)` into
`TotalSpace F E` is `C^n` over the ground field `𝕜`, with its original scalar structures. -/
theorem contMDiffAt_totalSpace_subbundle {X : ι → Π x, E x} {U : Set B}
    (hX : IsSubbundleFrameOn F V X U) (hU : IsOpen U) (hXn : ∀ i, CMDiff[U] n (T% (X i)))
    [letI := subbundleTopology F (F' := ι → 𝕜') V; FiberBundle (ι → 𝕜') (fun x ↦ V x)]
    [letI := subbundleTopology F (F' := ι → 𝕜') V; VectorBundle 𝕜 (ι → 𝕜') (fun x ↦ V x)]
    [letI := subbundleTopology F (F' := ι → 𝕜') V;
      ContMDiffVectorBundle n (ι → 𝕜') (fun x ↦ V x) IB]
    [letI := subbundleTopology F (F' := ι → 𝕜') V; MemTrivializationAtlas (hX.trivialization hU)]
    {p : TotalSpace (ι → 𝕜') (fun x ↦ V x)} (hp : p.proj ∈ U) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) (IB.prod 𝓘(𝕜, F)) n
      (fun q : TotalSpace (ι → 𝕜') (fun x ↦ V x) ↦ (⟨q.proj, q.snd⟩ : TotalSpace F E)) p := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  have hproj : ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) IB n
      (fun q : TotalSpace (ι → 𝕜') (fun x ↦ V x) ↦ q.proj) p :=
    (Bundle.contMDiff_proj (fun x ↦ V x)).contMDiffAt
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hproj, ?_⟩
  have hpE := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) p.proj
  have hA := (contMDiffAt_trivOperator (𝕜 := 𝕜) (𝕜' := 𝕜') (y₀ := p.proj)
    (fun i ↦ (hXn i).contMDiffAt (hU.mem_nhds hp)) hpE).comp p hproj
  let eV := hX.trivialization hU
  have hpV : p ∈ eV.source := eV.mem_source.mpr (by simpa [eV] using hp)
  have hcoord : ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) 𝓘(𝕜, ι → 𝕜') n (fun q ↦ (eV q).2) p :=
    ((eV.contMDiffOn (IB := IB) (n := n)).contMDiffAt (eV.open_source.mem_nhds hpV)).snd
  have hA' : ContMDiffAt (IB.prod 𝓘(𝕜, ι → 𝕜')) 𝓘(𝕜, (ι → 𝕜') →L[𝕜] F) n
      (fun q ↦ (trivOperator 𝕜' F X p.proj q.proj).restrictScalars 𝕜) p :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' (ι → 𝕜') F 𝕜 𝕜).toContinuousLinearMap
      |>.contDiff.comp_contMDiffAt hA
  refine (hA'.clm_apply hcoord).congr_of_eventuallyEq ?_
  filter_upwards [eV.open_source.mem_nhds hpV,
    hproj.continuousAt.preimage_mem_nhds
      ((trivializationAt F E p.proj).open_baseSet.mem_nhds hpE)] with q hqV hqE
  have hqU : q.proj ∈ U := by simpa [eV] using eV.mem_source.mp hqV
  dsimp only [Function.comp_apply, eV]
  rw [trivialization_apply hX hU hqU, ContinuousLinearMap.coe_restrictScalars',
    trivOperator_apply hqE, ← coe_basis_equivFun_symm hX hqU,
    LinearEquiv.symm_apply_apply]

end TauCeti.IsSubbundleFrameOn

namespace TauCeti

section ContMDiffFrames

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] {ι : Type*}

variable (IB n F ι) in
/-- Every point of the base has an open neighbourhood carrying a local frame of the family of
`𝕜'`-subspaces `V`, indexed by `ι`, whose members are `C^n` sections of `E` over the ground field
`𝕜`. Over `ℝ` or `ℂ`, when `ι` is finite and `E` is a `C^n` vector bundle, such a family, with the
subspace topology, is a `C^n` vector bundle with model fibre `ι → 𝕜'`, a `C^n` subbundle of `E`
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). With `𝕜' = ℂ` and `𝕜 = ℝ`
this covers complex subbundles of real-smooth complex vector bundles. -/
def HasLocalContMDiffSubbundleFrames (V : Π x, Submodule 𝕜' (E x)) : Prop :=
  ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
    ∃ X : ι → Π x, E x, IsSubbundleFrameOn F V X U ∧ ∀ i, CMDiff[U] n (T% (X i))

variable {V : Π x, Submodule 𝕜' (E x)}

/-- Unfolding `TauCeti.HasLocalContMDiffSubbundleFrames`. -/
theorem hasLocalContMDiffSubbundleFrames_iff :
    HasLocalContMDiffSubbundleFrames IB n F ι V ↔
      ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
        ∃ X : ι → Π x, E x, IsSubbundleFrameOn F V X U ∧ ∀ i, CMDiff[U] n (T% (X i)) :=
  Iff.rfl

namespace HasLocalContMDiffSubbundleFrames

variable [NormedSpace 𝕜' F] [VectorBundle 𝕜' F E] [IsRCLikeNormedField 𝕜']

/-- A family of subspaces with `C^n` local frames indexed by a finite type `ι` near every point is
a fibre bundle with fibre `ι → 𝕜'`, the topology of its total space being that of a subspace of
the total space of `E`. Its trivializations are those of all `C^n` local frames of `V` on open sets
(`TauCeti.IsSubbundleFrameOn.trivialization`). Use this definition as a local instance; it chooses
a local frame near every point. -/
@[instance_reducible]
def fiberBundle [Finite ι] (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    FiberBundle (ι → 𝕜') fun x ↦ V x :=
  letI := subbundleTopology F (F' := ι → 𝕜') V
  let U := fun x ↦ (hV x).choose
  have hU := fun x ↦ (hV x).choose_spec
  let X := fun x ↦ (hU x).2.2.choose
  have hX := fun x ↦ (hU x).2.2.choose_spec
  { totalSpaceMk_isInducing' := isInducing_totalSpaceMk_subbundle F (ι → 𝕜') V
    trivializationAtlas' :=
      {e | ∃ (U : Set B) (hU : IsOpen U) (Y : ι → Π x, E x) (hY : IsSubbundleFrameOn F V Y U),
        (∀ i, CMDiff[U] n (T% (Y i))) ∧ hY.trivialization hU = e}
    trivializationAt' := fun x ↦ (hX x).1.trivialization (hU x).1
    mem_baseSet_trivializationAt' := fun x ↦ by
      rw [IsSubbundleFrameOn.trivialization_baseSet]
      exact (hU x).2.1
    trivialization_mem_atlas' := fun x ↦ ⟨U x, (hU x).1, X x, (hX x).1, (hX x).2, rfl⟩ }

/-- The trivializations of `hV.fiberBundle` are the trivializations of the `C^n` local frames of
`V` on open sets. -/
theorem mem_trivializationAtlas_fiberBundle_iff [Finite ι]
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (e : letI := subbundleTopology F (F' := ι → 𝕜') V
      Trivialization (ι → 𝕜') (π (ι → 𝕜') fun x ↦ V x)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    e ∈ trivializationAtlas (ι → 𝕜') (fun x ↦ V x) ↔
      ∃ (U : Set B) (hU : IsOpen U) (Y : ι → Π x, E x) (hY : IsSubbundleFrameOn F V Y U),
        (∀ i, CMDiff[U] n (T% (Y i))) ∧ hY.trivialization hU = e :=
  Iff.rfl

/-- A family of subspaces with `C^n` local frames indexed by a finite type `ι` near every point,
with the subspace topology of the total space of `E` and the atlas of `hV.fiberBundle`, is a
topological vector bundle over `𝕜'` with model fibre `ι → 𝕜'`. -/
theorem vectorBundle [Fintype ι] (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    VectorBundle 𝕜' (ι → 𝕜') fun x ↦ V x :=
  vectorBundle_of_forall_mem_trivializationAtlas hV.fiberBundle fun e he ↦ by
    obtain ⟨U, hU, Y, hY, -, rfl⟩ := (mem_trivializationAtlas_fiberBundle_iff hV e).mp he
    exact ⟨U, hU, Y, hY, rfl⟩

variable [NormedAlgebra 𝕜 𝕜'] [∀ x, Module 𝕜 (E x)] [∀ x, IsScalarTower 𝕜 𝕜' (E x)]
  [IsScalarTower 𝕜 𝕜' F] [VectorBundle 𝕜 F E]

/-- **Smooth local frame criterion for subbundles.** If `E` is a `C^n` vector bundle over the
ground field `𝕜` and the family of `𝕜'`-subspaces `V` has `C^n` local frames indexed by a finite
type `ι` near every point, then `V`, with the subspace topology of the total space of `E` and the
atlas of `hV.fiberBundle`, is a `C^n` vector bundle with model fibre `ι → 𝕜'`: a `C^n` subbundle
of `E`. Its `𝕜`-vector bundle structure is the restriction of scalars of `hV.vectorBundle`. -/
theorem contMDiffVectorBundle [Fintype ι] [ContMDiffVectorBundle n F E IB]
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffVectorBundle n (ι → 𝕜') (fun x ↦ V x) IB := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  refine ⟨fun e e' he he' ↦ ?_⟩
  obtain ⟨U, hU, Y, hY, hYn, rfl⟩ := (mem_trivializationAtlas_fiberBundle_iff hV e).mp he.out
  obtain ⟨U', hU', Y', hY', hYn', rfl⟩ := (mem_trivializationAtlas_fiberBundle_iff hV e').mp he'.out
  have h := hY.contMDiffOn_coordChangeL hU hYn hY' hU' hYn'
  have hr : ContMDiffOn IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜] ι → 𝕜') n
      (fun y ↦ ((hY.trivialization hU).coordChangeL 𝕜' (hY'.trivialization hU') y :
        (ι → 𝕜') →L[𝕜'] ι → 𝕜').restrictScalars 𝕜) (U ∩ U') :=
    fun y hy ↦ (ContinuousLinearMap.restrictScalarsIsometry 𝕜' (ι → 𝕜') (ι → 𝕜') 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt (h y hy)
  simpa only [IsSubbundleFrameOn.trivialization_baseSet] using
    hr.congr fun y _ ↦ (Bundle.Trivialization.restrictScalars_coordChangeL 𝕜 𝕜' _ _).symm

/-- The canonical inclusion `(x, v) ↦ (x, ↑v)` of a subbundle given by `C^n` local frames into
the total space of `E` is `C^n` over the ground field. -/
theorem contMDiff_totalSpace_inclusion [Fintype ι] [ContMDiffVectorBundle n F E IB]
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiff (IB.prod 𝓘(𝕜, ι → 𝕜')) (IB.prod 𝓘(𝕜, F)) n
      (fun v : TotalSpace (ι → 𝕜') (fun x ↦ V x) ↦ (⟨v.proj, v.snd⟩ : TotalSpace F E)) := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  let := hV.contMDiffVectorBundle
  intro p
  obtain ⟨U, hU, hp, Y, hY, hYn⟩ := hV p.proj
  have : MemTrivializationAtlas (hY.trivialization hU) :=
    ⟨(mem_trivializationAtlas_fiberBundle_iff hV _).mpr ⟨U, hU, Y, hY, hYn, rfl⟩⟩
  exact hY.contMDiffAt_totalSpace_subbundle hU hYn hp

/-- A map into the total space of `E` with values in a subbundle given by `C^n` local frames,
which is `C^k` within `s` at `m₀` for some `k ≤ n`, is `C^k` within `s` at `m₀` as a map into the
subbundle, with the structures `hV.fiberBundle` and `hV.vectorBundle` installed by `letI`. -/
theorem contMDiffWithinAt_totalSpace_mk [Fintype ι] [ContMDiffVectorBundle n F E IB]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hk : k ≤ n) {b : M → B}
    {w : ∀ m, E (b m)} {s : Set M} {m₀ : M}
    (hw : ContMDiffWithinAt J (IB.prod 𝓘(𝕜, F)) k (fun m ↦ (⟨b m, w m⟩ : TotalSpace F E)) s m₀)
    (hmem : ∀ m, w m ∈ V (b m)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffWithinAt J (IB.prod 𝓘(𝕜, ι → 𝕜')) k
      (fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ : TotalSpace (ι → 𝕜') fun x ↦ V x)) s m₀ := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  have := hV.contMDiffVectorBundle
  have : ContMDiffVectorBundle k (ι → 𝕜') (fun x ↦ V x) IB := .of_le hk
  have : ContMDiffVectorBundle k F E IB := .of_le hk
  have : CompleteSpace 𝕜' := by
    let := IsRCLikeNormedField.rclike 𝕜'
    infer_instance
  obtain ⟨hb, hv⟩ := Bundle.contMDiffWithinAt_totalSpace_iff.mp hw
  obtain ⟨U, hU, hbU, Y, hY, hYn⟩ := hV (b m₀)
  let eV := hY.trivialization hU
  have : MemTrivializationAtlas eV :=
    ⟨(mem_trivializationAtlas_fiberBundle_iff hV _).mpr ⟨U, hU, Y, hY, hYn, rfl⟩⟩
  refine (eV.contMDiffWithinAt_iff (IM := J) (f := fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ :
    TotalSpace (ι → 𝕜') fun x ↦ V x)) (eV.mem_source.mpr (by simpa [eV] using hbU))).mpr
    ⟨hb, ?_⟩
  let eE := trivializationAt F E (b m₀)
  have hbE : b m₀ ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨L, hL, hLinv⟩ := ContMDiffAt.exists_contMDiffAt_leftInverse
    (IsSubbundleFrameOn.contMDiffAt_trivOperator (𝕜' := 𝕜') (y₀ := b m₀)
      (fun i ↦ ((hYn i).of_le hk).contMDiffAt (hU.mem_nhds hbU)) hbE)
    (.of_injective_of_finiteDimensional_domain (hY.injective_trivOperator hbU))
  have hLr : ContMDiffWithinAt J 𝓘(𝕜, F →L[𝕜] ι → 𝕜') k
      (fun m ↦ (L (b m)).restrictScalars 𝕜) s m₀ :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F (ι → 𝕜') 𝕜 𝕜
      ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt (hL.comp_contMDiffWithinAt m₀ hb)
  -- Read in `E`, the frame sends the coordinates `c` of `w m` back to `w m`; `L` undoes this.
  have key (m : M) (hmL : ∀ c, L (b m) (IsSubbundleFrameOn.trivOperator 𝕜' F Y (b m₀) (b m) c) = c)
      (hmU : b m ∈ U) (hmE : b m ∈ eE.baseSet) :
      (eV ⟨b m, ⟨w m, hmem m⟩⟩).2 = (L (b m)).restrictScalars 𝕜 (eE ⟨b m, w m⟩).2 := by
    set c := (hY.basis hmU).equivFun ⟨w m, hmem m⟩
    have hc : IsSubbundleFrameOn.trivOperator 𝕜' F Y (b m₀) (b m) c = (eE ⟨b m, w m⟩).2 := by
      rw [IsSubbundleFrameOn.trivOperator_apply hmE, ← hY.coe_basis_equivFun_symm hmU,
        LinearEquiv.symm_apply_apply]
    rw [IsSubbundleFrameOn.trivialization_apply hY hU (p := ⟨b m, ⟨w m, hmem m⟩⟩) hmU]
    dsimp only
    rw [ContinuousLinearMap.coe_restrictScalars', ← hc, hmL c]
  refine (hLr.clm_apply hv).congr_of_eventuallyEq ?_ (key m₀ hLinv.self_of_nhds hbU hbE)
  filter_upwards [Filter.Tendsto.eventually hb.continuousWithinAt hLinv,
    Filter.Tendsto.eventually hb.continuousWithinAt (hU.mem_nhds hbU),
    Filter.Tendsto.eventually hb.continuousWithinAt (eE.open_baseSet.mem_nhds hbE)]
    with m hmL hmU hmE
  exact key m hmL hmU hmE

/-- A map into the total space of `E` with values in a subbundle given by `C^n` local frames,
which is `C^k` at `m₀` for some `k ≤ n`, is `C^k` at `m₀` as a map into the subbundle, with the
structures `hV.fiberBundle` and `hV.vectorBundle` installed by `letI`. -/
theorem contMDiffAt_totalSpace_mk [Fintype ι] [ContMDiffVectorBundle n F E IB]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) (hk : k ≤ n) {b : M → B}
    {w : ∀ m, E (b m)} {m₀ : M}
    (hw : ContMDiffAt J (IB.prod 𝓘(𝕜, F)) k (fun m ↦ (⟨b m, w m⟩ : TotalSpace F E)) m₀)
    (hmem : ∀ m, w m ∈ V (b m)) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    ContMDiffAt J (IB.prod 𝓘(𝕜, ι → 𝕜')) k
      (fun m ↦ (⟨b m, ⟨w m, hmem m⟩⟩ : TotalSpace (ι → 𝕜') fun x ↦ V x)) m₀ :=
  hV.contMDiffWithinAt_totalSpace_mk hk hw hmem

end HasLocalContMDiffSubbundleFrames

end ContMDiffFrames

section OrthogonalProjections

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

end OrthogonalProjections

section Operators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]

/-- **Local frames from a smooth family of operators of constant rank.** Let `e` be a
trivialization of `E` in its atlas and let `A y` be operators on the model fibre `F`, depending
`C^n` on `y` in an open subset `U₀` of the base set of `e`, all of rank `r`. Read through `e`, their
ranges are subspaces of the fibres `E y`; near every point of `U₀` these have a `C^n` local frame
of size `r`. -/
theorem _root_.Bundle.Trivialization.exists_isSubbundleFrameOn_map_symmₗ {r : ℕ}
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {U₀ : Set B} (hU₀ : IsOpen U₀)
    (hU₀e : U₀ ⊆ e.baseSet)
    {A : B → F →L[𝕜] F} (hA : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n A U₀)
    (hr : ∀ y ∈ U₀, finrank 𝕜 (A y).range = r) {x₀ : B} (hx₀ : x₀ ∈ U₀) :
    ∃ U ⊆ U₀, IsOpen U ∧ x₀ ∈ U ∧ ∃ X : Fin r → Π x, E x,
      IsSubbundleFrameOn F (fun y ↦ (A y).range.map (e.symmₗ 𝕜 y)) X U ∧
      ∀ i, CMDiff[U] n (T% (X i)) := by
  let β := Module.finBasisOfFinrankEq 𝕜 (A x₀).range (hr x₀ hx₀)
  choose u hu using fun k ↦ LinearMap.mem_range.mp (β k).property
  set Y : B → Fin r → F := fun y k ↦ A y (u k)
  have hYc : ContinuousOn Y U₀ :=
    continuousOn_pi.mpr fun k ↦ hA.continuousOn.clm_apply continuousOn_const
  have hY₀ : LinearIndependent 𝕜 (Y x₀) := by
    have hY : Y x₀ = fun k ↦ ((β k : (A x₀).range) : F) := funext hu
    rw [hY]
    exact β.linearIndependent.map' (A x₀).range.subtype (Submodule.ker_subtype _)
  obtain ⟨U, hUU₀, hU, hx₀U, hYU⟩ := exists_isOpen_linearIndependent_span_range_eq hU₀ hYc
    (fun y _ k ↦ LinearMap.mem_range_self _ _) hr hx₀ hY₀
  -- Read through `e`, a `C^n` family of vectors of `F` is a `C^n` family of sections.
  have hX (k : Fin r) : CMDiff[U₀] n (T% (fun y ↦ e.symm y (Y y k))) :=
    e.contMDiffOn_section_symm hU₀e (hA.clm_apply contMDiffOn_const)
  refine ⟨U, hUU₀, hU, hx₀U, fun k y ↦ e.symm y (Y y k),
    ⟨fun k ↦ (hX k).continuousOn.mono hUU₀, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩,
    fun k ↦ (hX k).mono hUU₀⟩
  · simpa [Function.comp_def, e.symmₗ_apply (hU₀e (hUU₀ hy))] using
      (hYU y hy).1.map' (e.symmₗ 𝕜 y) (LinearMap.ker_eq_bot.mpr (e.symmₗ_injective 𝕜
        (hU₀e (hUU₀ hy))))
  · rw [← (hYU y hy).2, Submodule.map_span, ← range_comp, e.coe_symmₗ (hU₀e (hUU₀ hy)),
      comp_def]

end Operators

section FibrewiseProjections

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [CompleteSpace 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {E₁ : B → Type*}
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, Module 𝕜' (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁] [ContMDiffVectorBundle n F₁ E₁ IB]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜' F₂]
  [FiniteDimensional 𝕜' F₂] {E₂ : B → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜' (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜' F₂ E₂]

end FibrewiseProjections

section SubbundleInclusion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]

section SameBase

variable [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] [IsManifold IB n B]
  {V : Π x : B, Submodule 𝕜 (E x)}
  [TopologicalSpace (TotalSpace F' (fun x ↦ V x))] [FiberBundle F' (fun x ↦ V x)]
  [VectorBundle 𝕜 F' (fun x ↦ V x)] [ContMDiffVectorBundle n F' (fun x ↦ V x) IB]

end SameBase

section AlongEmbedding

variable [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] [IsManifold IB n B]
  [IsManifold IB' n B'] [IB'.Boundaryless]

end AlongEmbedding

end SubbundleInclusion

end TauCeti
