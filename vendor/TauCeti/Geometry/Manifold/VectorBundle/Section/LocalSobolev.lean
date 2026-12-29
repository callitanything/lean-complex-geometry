/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/LocalSobolev.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.BesselPotential.Local
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization

/-!
# Local Sobolev regularity of distributions on manifolds

Let `V → M` be a smooth real vector bundle over a smooth manifold modelled on a finite-dimensional
real inner product space `E`, and let `T` be a real continuous linear functional on the bundle tests
`TauCeti.BundleTest I F V`, for instance a distributional section of a bundle
(`TauCeti.BundleDistribution`). In a smooth chart `c` with smooth inverse and a bundle frame `t`
over its source, `T` has a local representative on the chart target
(`Bundle.Trivialization.chartDistributionCLM`), a distribution with values in the dual of the model
fibre `F`. Its component along `v : F` (`Bundle.Trivialization.chartComponent`) is the complex
distribution `φ ↦ T (φ • v)` on the chart target, the test function `φ • v` being extended to a
bundle test through the chart and the frame.
The functional `T` is **`H^s` near `x`** (`TauCeti.BundleTest.IsLocallySobolevAt`) when, in some
such chart at `x` and frame, all these components are `H^s` near `c x`
(`Distribution.IsLocallySobolevAt`). This is the local Sobolev space `H^s_loc` of distributions
on a manifold with values in a bundle, defined pointwise; its complement is the **`H^s` singular
support** of `T` (`TauCeti.BundleTest.sobolevSingularSupport`).

The main result is that the chart and the frame do not matter: `T` is `H^s` near `x` exactly when
its components are `H^s` near `c x` in any chart `c` at `x` and any frame
(`TauCeti.BundleTest.isLocallySobolevAt_iff`). This is the case `P = H^s` of the construction of
local regularity on bundles from an invariant notion `P` of local regularity on `E`
(`TauCeti.BundleTest.IsLocallyAt`), since being `H^s` near a point is invariant under smooth
multiples, restriction and smooth changes of variables
(`Distribution.isInvariantLocalRegularity_isLocallySobolevAt`).

The same holds on the `Lᵖ` scale of the Bessel-potential spaces `H^{s,p}`, `1 < p < ∞`: `T` is
**`H^{s,p}` near `x`** (`TauCeti.BundleTest.IsLocallyMemSobolevAt`) when, in some chart at `x` and
frame, all its components are `H^{s,p}` near `c x` (`Distribution.IsLocallyMemSobolevAt`), and
the chart and the frame do not matter (`TauCeti.BundleTest.isLocallyMemSobolevAt_iff`), since
being `H^{s,p}` near a point is an invariant notion of local regularity for `1 < p < ∞`
(`Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt`). This is the local space
`H^{s,p}_loc` of distributions on a manifold with values in a bundle; for `p = 2` it is the local
Sobolev space `H^s_loc` above (`TauCeti.BundleTest.isLocallyMemSobolevAt_two_iff`).

## Main declarations

* `TauCeti.BundleTest.IsLocallySobolevAt`: the functional `T` is `H^s` near a point of `M`, and
  `TauCeti.BundleTest.isLocallySobolevAt_iff`, its characterization in every chart and frame.
* `TauCeti.BundleTest.sobolevSingularSupport`: the `H^s` singular support, a closed subset of `M`
  (`TauCeti.BundleTest.isClosed_sobolevSingularSupport`) growing with `s`, with the rules for
  sums, differences, negatives and scalar multiples.
* `TauCeti.BundleTest.exists_forall_isLocallySobolevAt`: on a manifold without boundary every
  functional on bundle tests has a finite Sobolev order near every compact set.
* `TauCeti.BundleTest.IsLocallyMemSobolevAt`: the functional `T` is `H^{s,p}` near a point of `M`,
  and `TauCeti.BundleTest.isLocallyMemSobolevAt_iff`, its characterization in every chart and
  frame for `1 < p < ∞`; `TauCeti.BundleTest.isLocallyMemSobolevAt_two_iff` compares it with
  `TauCeti.BundleTest.IsLocallySobolevAt` for `p = 2`.
* `TauCeti.BundleTest.exists_forall_isLocallyMemSobolevAt`: on a manifold without boundary every
  functional on bundle tests has, for `1 < p < ∞`, a finite `H^{s,p}` order near every compact
  set.
* `TauCeti.BundleTest.sobolevSingularSupport_delta`,
  `TauCeti.BundleTest.sobolevSingularSupport_delta_eq_empty`: in dimension `d > 0` the point mass
  `δ_x ℓ` with `ℓ ≠ 0` has `H^s` singular support `{x}` for `s ≥ -d / 2`, and it is `H^s`
  everywhere for `s < -d / 2`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Appendix B.1 (the local Sobolev spaces `H^s_loc` on manifolds, defined chart by chart).
* M. Taylor, *Partial Differential Equations I*, second edition, Springer, 2011, Chapter 4, §3
  (Sobolev spaces on manifolds and their invariance under coordinate changes).
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Complex Distribution ContinuousLinearMap
open scoped ENNReal Manifold ContDiff Distributions Topology CompactConvergenceCLM

/-! ### Local Sobolev regularity on the manifold -/

namespace TauCeti.BundleTest

open Bundle Bundle.Trivialization

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- A real functional `T` on bundle tests is **`H^s` near `x`** if, in some smooth chart `c` at `x`
with smooth inverse and some frame `t` over its source, the component `φ ↦ T (φ • v)` of the local
representative of `T` along every `v : F` is `H^s` near `c x`
(`TauCeti.BundleTest.IsLocallyAt` for `Distribution.IsLocallySobolevAt`). The chart and the frame
do not matter (`TauCeti.BundleTest.isLocallySobolevAt_iff`).

The notion is meant for a boundaryless model `I`, where such charts exist at every point. At a
boundary point of a manifold with boundary there is no chart into `E`, and `T` is never `H^s`
there. -/
def IsLocallySobolevAt (s : ℝ) (T : BundleTest I F V →L_c[ℝ] ℝ) (x : M) : Prop :=
  IsLocallyAt (fun _ S y ↦ S.IsLocallySobolevAt s y) T x

/-- Being `H^s` near `x` is `TauCeti.BundleTest.IsLocallyAt` for
`Distribution.IsLocallySobolevAt`. -/
theorem isLocallySobolevAt_def {s : ℝ} {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M} :
    IsLocallySobolevAt s T x ↔ IsLocallyAt (fun _ S y ↦ S.IsLocallySobolevAt s y) T x :=
  Iff.rfl

/-- **Local Sobolev regularity in any chart and frame.** For a smooth chart `c` at `x` with smooth
inverse and a frame `t` over its source, `T` is `H^s` near `x` exactly when every component of
its local representative in `(t, c)` is `H^s` near `c x`. -/
theorem isLocallySobolevAt_iff {s : ℝ} (T : BundleTest I F V →L_c[ℝ] ℝ)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) {x : M} (hx : x ∈ c.source) :
    IsLocallySobolevAt s T x ↔
      ∀ v, (t.chartComponent c hc hct T v).IsLocallySobolevAt s (c x) :=
  isLocallyAt_iff (isInvariantLocalRegularity_isLocallySobolevAt s) T hc hcs hct hx

/-! ### Local `H^{s,p}` regularity on the manifold -/

section MemSobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Boundaryless

variable [I.Boundaryless]

end Boundaryless

end MemSobolev

/-! ### The `H^s` singular support -/

variable (I) in
/-- The **`H^s` singular support** of a real functional `T` on bundle tests: the points of `M` near
which `T` is not `H^s`. -/
def sobolevSingularSupport (s : ℝ) (T : BundleTest I F V →L_c[ℝ] ℝ) : Set M :=
  {x | ¬ IsLocallySobolevAt s T x}

@[simp]
theorem mem_sobolevSingularSupport_iff {s : ℝ} {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M} :
    x ∈ sobolevSingularSupport I s T ↔ ¬ IsLocallySobolevAt s T x :=
  Iff.rfl

/-! ### Manifolds without boundary -/

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, the zero functional is `H^s` near every point. -/
theorem isLocallySobolevAt_zero (s : ℝ) (x : M) :
    IsLocallySobolevAt s (0 : BundleTest I F V →L_c[ℝ] ℝ) x :=
  isLocallyAt_zero _ (isInvariantLocalRegularity_isLocallySobolevAt s).toIsLocalRegularity x

/-! ### Point masses -/

end Boundaryless

end TauCeti.BundleTest
