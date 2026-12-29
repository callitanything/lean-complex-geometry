/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/WaveFrontSet.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.ChangeOfVariables
public import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.MicrolocalRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The wave front set of a functional on bundle tests

Let `V → M` be a smooth real vector bundle over a smooth manifold modelled on a
finite-dimensional real inner product space `E`, and let `T` be a real continuous linear functional
on the bundle tests `TauCeti.BundleTest I F V`, for instance a distributional section of a bundle
(`TauCeti.BundleDistribution`). In a smooth chart `c` with smooth inverse and a bundle frame `t`
over its source, `T` has a local representative on the chart target
(`Bundle.Trivialization.chartDistributionCLM`). Its **component along** `v : F`
(`Bundle.Trivialization.chartComponent`, in
`TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent`) is the complex distribution
`φ ↦ T (φ • v)` on the chart target, the test function `φ • v` being extended to a bundle test
through the chart and the frame.
As for vector-valued distributions (`Distribution.vectorWaveFrontSet`), `T` is microlocally smooth
in the chart at `(y, η)` when all these components are.

Microlocal smoothness is an invariant notion of microlocal regularity
(`Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt`), so this notion does not
depend on the chart or the frame: for two charts `c`, `c'` with frames `t`, `t'`, and a point
`y = c' x` with `x` in both chart sources,

`S'_v` is microlocally smooth at `(y, Dκ(y)ᵀ η)` for all `v` if and only if
`S_v` is microlocally smooth at `(κ y, η)` for all `v`,

where `S_v` and `S'_v` are the components in `(t, c)` and in `(t', c')`, and `κ = c ∘ c'⁻¹` is the
chart transition (`Bundle.Trivialization.forall_chartComponent_microlocal_iff`).

So covectors transform by the transpose of the derivative of the transition, and on a manifold
without boundary microlocal smoothness of `T` at a covector `ξ ∈ T*ₓM` is well defined: it is
microlocal smoothness of the components in any chart `c` at `x`, at `c x` in the direction of the
covector `ξ ∘ D(c⁻¹)(c x)` read in the chart (`TauCeti.BundleTest.IsMicrolocallySmoothAt`,
`TauCeti.BundleTest.isMicrolocallySmoothAt_iff`). The **wave front set** of `T`
(`TauCeti.BundleTest.waveFrontSet`) is the set of nonzero covectors of the cotangent bundle
`TauCeti.CotangentBundle I M` at which `T` is not microlocally smooth.

Multiplying `T` by a smooth function `f` multiplies its local representatives by `f` read in the
chart, so the Euclidean behaviour of the wave front set under smooth multiplication carries over:
on a manifold without boundary `WF(f T)` lies in `WF(T)` over the support of `f`, and in general
it agrees with `WF(T)` where `f ≠ 0`.

## The argument

Microlocal smoothness of `T` is `TauCeti.BundleTest.IsMicrolocallyAt` for
`Distribution.IsMicrolocallySmoothAt`, and its wave front set is the singular set
`TauCeti.BundleTest.microlocalSingularSet` for it. Their chart and frame independence, conicity,
linearity, openness and behaviour under smooth multiplication are the general facts about invariant
notions of microlocal regularity on bundles (`TauCeti.BundleTest.isMicrolocallyAt_iff`,
`TauCeti.BundleTest.isOpen_diff_microlocalSingularSet`,
`TauCeti.BundleTest.microlocalSingularSet_smulLeftDualCLM_subset`).

## Main declarations

* `TauCeti.BundleTest.IsMicrolocallySmoothAt`: microlocal smoothness of `T` at a covector of `M`,
  with its defining property `TauCeti.BundleTest.isMicrolocallySmoothAt_def`, and
  `TauCeti.BundleTest.isMicrolocallySmoothAt_iff`, its characterization in every chart and frame.
* `TauCeti.BundleTest.IsMicrolocallyAt.cutoffCLM_chartComponent`: a component of `T` in a chart
  whose inverse agrees with that of `c` near `c x`, cut off and extended by zero, satisfies an
  invariant notion of microlocal regularity at `c x` in the direction of every covector at `x`
  where `T` does.
* `TauCeti.BundleTest.waveFrontSet`: the wave front set of `T`, a subset of the cotangent bundle,
  with its defining property `TauCeti.BundleTest.waveFrontSet_eq_microlocalSingularSet`, empty
  for `T = 0` on a manifold without boundary (`TauCeti.BundleTest.waveFrontSet_zero`).
* `TauCeti.BundleTest.mem_waveFrontSet_or_of_mem_chartComponent`: a covector read in a chart as a
  wave front covector of a component of `T`, or as a zero covector over its support, is a wave
  front covector of `T` or a zero covector over the support of `T`.
* `TauCeti.BundleTest.mk_smul_mem_waveFrontSet_iff`: the wave front set is conic.
* `TauCeti.BundleTest.isMicrolocallySmoothAt_neg_iff`,
  `TauCeti.BundleTest.mk_neg_mem_waveFrontSet_iff`: the wave front set of a real functional is
  symmetric under `ξ ↦ -ξ`, since its components are real distributions and complex conjugation
  reflects the wave front set of a distribution (`Distribution.waveFrontSet_conj`).
* `TauCeti.BundleTest.waveFrontSet_add_subset`, `TauCeti.BundleTest.waveFrontSet_smul`: the wave
  front set of a sum lies in the union, and nonzero real multiples do not change it.
* `TauCeti.BundleTest.isMicrolocallySmoothAt_of_notMem_dsupport`,
  `TauCeti.BundleTest.waveFrontSet_subset_dsupport`: on a manifold without boundary, `T` is
  microlocally smooth over every point outside its support, so the wave front set lies over the
  support of `T`.
* `TauCeti.BundleTest.waveFrontSet_subset_of_isMicrolocallySmoothAt`: a pointwise transfer of
  microlocal smoothness along linear maps `A x : T_x M → T_{f x} N`, such as `D f(x)`, bounds the
  wave front set by `{(x, η ∘ A x) | (f x, η) ∈ WF(T)}`; pullbacks of distributions use it.
* `TauCeti.BundleTest.singularSupport`: the singular support of `T`, the points near which `T` is
  not smooth, read in a chart and a frame; on a manifold with boundary it contains every boundary
  point. It does not depend on the chart and the frame
  (`TauCeti.BundleTest.notMem_singularSupport_iff`), and it is closed
  (`TauCeti.BundleTest.isClosed_singularSupport`).
* `TauCeti.BundleTest.proj_image_waveFrontSet`: on a manifold without boundary, the projection of
  the wave front set to `M` is the singular support, which lies in the support
  (`TauCeti.BundleTest.singularSupport_subset_dsupport`).
* `TauCeti.BundleTest.waveFrontSet_delta`: the point mass `δ_x ℓ` with `ℓ ≠ 0` has wave front set
  the nonzero covectors at `x`, so its singular support is `{x}` in positive dimension
  (`TauCeti.BundleTest.singularSupport_delta`).
* `TauCeti.BundleTest.isOpen_setOf_isMicrolocallySmoothAt`: microlocal smoothness is an open
  condition on the cotangent bundle, so the wave front set is closed in the complement of the
  zero section (`TauCeti.BundleTest.isOpen_diff_waveFrontSet`).
* `TauCeti.BundleTest.waveFrontSet_smulLeftDualCLM_subset`,
  `TauCeti.BundleTest.mem_waveFrontSet_smulLeftDualCLM_iff`: the wave front set of a smooth
  multiple `f T` (`TauCeti.BundleTest.smulLeftDualCLM`) lies in that of `T` over the support of
  `f` on a manifold without boundary, with equality over the points where `f` does not vanish.
* `Bundle.Trivialization.forall_isMicrolocallySmoothAt_chartComponent_iff`: for a bundle with
  fibre `ℂ`, every component of `T` is microlocally smooth at `(y, η)` exactly when the complex
  component `S₁ - i Sᵢ` (`Bundle.Trivialization.complexChartComponent`) is microlocally smooth at
  `(y, η)` and at `(y, -η)`.

## Singular support

`T` is smooth near `x` when, in a chart `c` at `x` and a frame, all components of its local
representative are smooth functions near `c x` (`Distribution.singularSupport`). As for the wave
front set, this is meant for a manifold without boundary: at a boundary point there is no chart
into `E`, so every boundary point lies in the singular support. The Euclidean
theorem that a distribution is smooth near a point exactly when it is microlocally smooth at that
point in every nonzero direction
(`Distribution.notMem_singularSupport_iff_forall_isMicrolocallySmoothAt`) turns this into
microlocal smoothness of `T` at every nonzero covector at `x`, since the differential of the
inverse chart identifies the covectors at `x` with the vectors of `E`. The latter condition does
not mention the chart, which gives the independence of the chart and the frame, and the
projection theorem.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (the wave front set on a manifold, after Theorem 8.2.4) and §8.1 (the
  wave front set of a vector-valued distribution).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Complex Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology InnerProduct CompactConvergenceCLM

/-! ### Microlocal smoothness on the manifold -/

namespace TauCeti.BundleTest

open Bundle Bundle.Trivialization InnerProductSpace

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- A real functional `T` on bundle tests is **microlocally smooth** at a covector `ξ` at `x` if,
in some smooth chart `c` at `x` with smooth inverse and some frame `t` over its source, every
component of the local representative of `T` is microlocally smooth at `c x` in the direction of
the covector `ξ ∘ D(c⁻¹)(c x)` read in the chart, identified with a vector of `E` through the inner
product. The chart and the frame do not matter (`TauCeti.BundleTest.isMicrolocallySmoothAt_iff`).

The notion is meant for a boundaryless model `I`, where such charts exist at every point. At a
boundary point of a manifold with boundary there is no chart into `E`, and `T` is never
microlocally smooth there. -/
def IsMicrolocallySmoothAt (T : BundleTest I F V →L_c[ℝ] ℝ) (x : M)
    (ξ : TangentSpace I x →L[ℝ] ℝ) : Prop :=
  IsMicrolocallyAt (fun _ S y η ↦ S.IsMicrolocallySmoothAt y η) T x ξ

/-! ### Conicity and linearity -/

section Pullback

variable {E' H' N F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J] [IsManifold J ∞ N]

end Pullback

/-! ### The singular support and the projection of the wave front set -/

section SingularSupport

variable [MeasurableSpace E] [BorelSpace E]

variable (I) in
/-- The **singular support** of a real functional `T` on bundle tests: the points `x` near which
`T` is not smooth, that is, such that in no smooth chart `c` at `x` with smooth inverse and frame
`t` over its source are all the components of the local representative of `T` smooth functions
near `c x`. The chart and the frame do not matter (`TauCeti.BundleTest.notMem_singularSupport_iff`),
and on a manifold without boundary the singular support is the projection of the wave front set
(`TauCeti.BundleTest.proj_image_waveFrontSet`).

The notion is meant for a boundaryless model `I`, where such charts exist at every point. At a
boundary point of a manifold with boundary there is no chart into `E`, so every boundary point lies
in the singular support, even for `T = 0`. -/
def singularSupport (T : BundleTest I F V →L_c[ℝ] ℝ) : Set M :=
  {x | ¬ ∃ (t : Trivialization F (π F V)) (_ : MemTrivializationAtlas t)
    (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (_ : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet), x ∈ c.source ∧
    ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v)}

theorem mem_singularSupport_iff {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M} :
    x ∈ singularSupport I T ↔ ¬ ∃ (t : Trivialization F (π F V)) (_ : MemTrivializationAtlas t)
      (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
      (_ : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet),
      x ∈ c.source ∧ ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v) :=
  Iff.rfl

/-- In a smooth chart `c` at `x` with smooth inverse and a frame `t` over its source, all
components of the local representative of `T` are smooth near `c x` exactly when `T` is
microlocally smooth at every nonzero covector at `x`. -/
private theorem forall_notMem_singularSupport_chartComponent_iff
    (T : BundleTest I F V →L_c[ℝ] ℝ) {t : Trivialization F (π F V)} [MemTrivializationAtlas t]
    {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet) {x : M}
    (hx : x ∈ c.source) :
    (∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v)) ↔
      ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ξ ≠ 0 → IsMicrolocallySmoothAt T x ξ := by
  have hcx : c x ∈ (⟨c.target, c.open_target⟩ : Opens E) := c.map_source hx
  exact (forall_congr' fun v ↦
    Distribution.notMem_singularSupport_iff_forall_isMicrolocallySmoothAt hcx).trans
      (forall_chartComponent_iff_forall_isMicrolocallyAt
        isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T hc hcs hct hx)

/-- **The singular support in any chart and frame.** For a smooth chart `c` at `x` with smooth
inverse and a frame `t` over its source, `x` lies outside the singular support of `T` exactly when
every component of the local representative of `T` in `(t, c)` is a smooth function near `c x`. -/
theorem notMem_singularSupport_iff (T : BundleTest I F V →L_c[ℝ] ℝ)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) {x : M} (hx : x ∈ c.source) :
    x ∉ singularSupport I T ↔
      ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct T v) := by
  rw [mem_singularSupport_iff, not_not]
  refine ⟨fun ⟨t₀, _, c₀, hc₀, hcs₀, hct₀, hx₀, h₀⟩ ↦ ?_, fun h ↦ ⟨t, inferInstance, c, hc, hcs,
    hct, hx, h⟩⟩
  exact (forall_notMem_singularSupport_chartComponent_iff T hc hcs hct hx).2
    ((forall_notMem_singularSupport_chartComponent_iff T hc₀ hcs₀ hct₀ hx₀).1 h₀)

end SingularSupport

/-! ### Point masses -/

/-! ### Closedness of the wave front set -/

/-! ### Multiplication by smooth functions -/

section SmulLeft

end SmulLeft

end TauCeti.BundleTest

/-! ### Components of a functional on a bundle with fibre `ℂ` -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℂ V)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I] [IsManifold I ∞ M]
  {t : Trivialization ℂ (π ℂ V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source} {hct : c.source ⊆ t.baseSet}

end Bundle.Trivialization
