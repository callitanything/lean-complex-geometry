/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/SobolevWaveFrontSet/SingularSupport.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Smoothness
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily

/-!
# Sobolev wave front sets and singular supports of functionals on bundle tests

Let `V → M` be a smooth real vector bundle over a smooth manifold modelled on a finite-dimensional
real inner product space `E`, and let `T` be a real continuous linear functional on the bundle tests
`TauCeti.BundleTest I F V`, for instance a distributional section of a bundle. This file relates
the `H^s` wave front set of `T` (`TauCeti.BundleTest.sobolevWaveFrontSet`) to its `H^s` singular
support (`TauCeti.BundleTest.sobolevSingularSupport`), and the Sobolev scale to the wave front
set and the singular support (`TauCeti.BundleTest.waveFrontSet`,
`TauCeti.BundleTest.singularSupport`).

* **The projection of the `H^s` wave front set is the `H^s` singular support**
  (`TauCeti.BundleTest.proj_image_sobolevWaveFrontSet`): on a manifold without boundary, `T` is
  `H^s` near `x` exactly when it is microlocally `H^s` at every nonzero covector at `x`
  (`TauCeti.BundleTest.isLocallySobolevAt_iff_forall_isMicrolocallySobolevAt`). At the zero
  covector, microlocal `H^s` regularity is local `H^s` regularity
  (`TauCeti.BundleTest.isMicrolocallySobolevAt_zero_covector_iff`).
* **The wave front set is the closure of the `H^s` wave front sets**: `T` is microlocally smooth at
  a covector exactly when it is microlocally `H^s`, for every `s`, at every covector of a
  neighbourhood independent of `s`
  (`TauCeti.BundleTest.isMicrolocallySmoothAt_iff_eventually_forall_isMicrolocallySobolevAt`), so
  that

  `WF(T) = (T*M \ 0) ∩ closure (⋃ s, WF_s(T))`

  (`TauCeti.BundleTest.waveFrontSet_eq_inter_closure_iUnion_sobolevWaveFrontSet`). The closure is
  needed: covectors at which `T` has singularities of ever higher Sobolev regularity can
  accumulate at a covector at which `T` is microlocally `H^s` for every `s`.
* **The singular support is the closure of the `H^s` singular supports**: on a manifold without
  boundary, `T` is smooth near `x` exactly when, for every `s`, it is `H^s` near every point of a
  neighbourhood of `x` independent of `s`
  (`TauCeti.BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt`), so that
  `singsupp T = closure (⋃ s, singsupp_s T)`
  (`TauCeti.BundleTest.singularSupport_eq_closure_iUnion_sobolevSingularSupport`).
* **Point masses**: on a manifold without boundary of dimension `d`, the point mass `δ_x ℓ` with
  `ℓ ≠ 0` has `H^s` wave front set the nonzero covectors at `x` for `s ≥ -d / 2`
  (`TauCeti.BundleTest.sobolevWaveFrontSet_delta`), and empty `H^s` wave front set for `s < -d / 2`
  (`TauCeti.BundleTest.sobolevWaveFrontSet_delta_eq_empty`).

Together with a microlocal elliptic estimate `WF_{s+m}(T) ⊆ WF_s(P T) ∪ Char(P)` valid for every
`s`, the closure statement gives `WF(T) ⊆ WF(P T) ∪ Char(P)`, since `WF(P T) ∪ Char(P)` is closed
in the complement of the zero section. This is how microlocal regularity on the Sobolev scale
yields microlocal smoothness on a manifold.

## The argument

Each statement holds for the components of `T` in a chart and a frame, by the Euclidean theorems
`Distribution.isLocallySobolevAt_iff_forall_isMicrolocallySobolevAt`,
`Distribution.isMicrolocallySmoothAt_iff_eventually_forall_isMicrolocallySobolevAt`,
`Distribution.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt` and
`Distribution.sobolevWaveFrontSet_delta`. Reading covectors at `x` in a chart `c` is a bijection
onto the covectors of `E` that sends only the zero covector to zero, so the nonzero covectors at
`x` correspond to the nonzero directions at `c x`
(`TauCeti.BundleTest.forall_chartComponent_iff_forall_isMicrolocallyAt`), and the projections are
instances of `TauCeti.BundleTest.proj_image_microlocalSingularSet`. For the neighbourhoods in the
cotangent bundle, the pullback `(y, p) ↦ p ∘ Dc(c⁻¹ y)` of a point `y` of the chart target and a
covector `p ∈ E*` to a covector of `M` at `c⁻¹ y` is continuous on `E × E*`
(`TauCeti.CotangentBundle.continuousAt_mk_symm_comp_mfderiv`) and inverts the reading of covectors
in the chart, so a neighbourhood of a covector of `M` pulls back to a neighbourhood of its reading
(`TauCeti.CotangentBundle.eventually_mk_symm_comp_mfderiv_of_eventually`). Vectors `η` of `E`
are read as covectors `⟪η, ·⟫` through `toDual`.

## References

* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997, §11.1
  (the `H^s` wave front set, its projection, and its relation to the wave front set).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (the wave front set on a manifold).
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Distribution
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

open Bundle Bundle.Trivialization InnerProductSpace

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M} {s : ℝ}

/-! ### The projection of the `H^s` wave front set -/

/-! ### The wave front set as the closure of the `H^s` wave front sets -/

/-! ### The singular support as the closure of the `H^s` singular supports -/

section Boundaryless

variable [I.Boundaryless]

/-- **Smoothness from every Sobolev order.** On a manifold without boundary, a real functional on
bundle tests is smooth near `x` exactly when, for every `s`, it is `H^s` near every point of a
neighbourhood of `x` that does not depend on `s`. -/
theorem notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt :
    x ∉ singularSupport I T ↔ ∀ᶠ y in 𝓝 x, ∀ s, IsLocallySobolevAt s T y := by
  obtain ⟨c, hc, hcs, hct, hx⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  have hcx : c x ∈ (⟨c.target, c.open_target⟩ : Opens E) := c.map_source hx
  rw [notMem_singularSupport_iff T hc hcs hct hx]
  simp_rw [Distribution.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt hcx]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · -- Finitely many components, along a basis of `F`, control all of them.
    let b := Module.finBasis ℝ F
    have hb := eventually_all.2 fun i ↦ h (b i)
    filter_upwards [(c.continuousAt hx).eventually hb, c.open_source.mem_nhds hx]
      with y hy hyc s
    exact (isLocallySobolevAt_iff T hc hcs hct hyc).2 <|
      chartComponent_of_basis (isInvariantLocalRegularity_isLocallySobolevAt s).toIsLocalRegularity
        b T (c.map_source hyc) fun i ↦ hy i s
  · have hx' : ∀ᶠ y in 𝓝 (c.symm (c x)), ∀ s, IsLocallySobolevAt s T y := by
      rwa [c.left_inv hx]
    filter_upwards [(c.continuousAt_symm (c.map_source hx)).eventually hx',
      c.open_target.mem_nhds (c.map_source hx)] with y hy hyt s
    have hv := (isLocallySobolevAt_iff T hc hcs hct (c.map_target hyt)).1 (hy s) v
    rwa [c.right_inv hyt] at hv

/-- **The singular support is the closure of the `H^s` singular supports.** On a manifold without
boundary, the singular support of a real functional on bundle tests is the closure of the union
over all real `s` of its `H^s` singular supports. -/
theorem singularSupport_eq_closure_iUnion_sobolevSingularSupport (T : BundleTest I F V →L_c[ℝ] ℝ) :
    singularSupport I T = closure (⋃ s, sobolevSingularSupport I s T) := by
  ext x
  rw [← not_iff_not, notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt,
    mem_closure_iff_frequently, not_frequently]
  simp only [mem_iUnion, mem_sobolevSingularSupport_iff, not_exists, not_not]

/-! ### Point masses -/

end Boundaryless

end TauCeti.BundleTest
