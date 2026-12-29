/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Distribution.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Topology
public import TauCeti.Analysis.Distribution.TestFunction.DualEquiv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.LinearAlgebra.Density.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable

/-!
# Bundle test sections and distributions on manifolds

Let `V → M` be a smooth real vector bundle over a smooth manifold. Its **bundle tests**
`TauCeti.BundleTest I F V` are the compactly supported smooth sections of `V`, with the final
locally convex topology of their fixed-compact support stages
(`ContMDiffSection.compactlySupportedTopology`), computed in the preferred trivializations
`trivializationAt F V x`. Every covering family of smooth frames gives the same topology
(`TauCeti.BundleTest.instTopologicalSpace_eq_compactlySupportedTopology`), so this choice is
only a normalization. The topology is Hausdorff and makes the bundle tests a locally convex
real topological vector space. Over a Hausdorff Lindelöf manifold, for instance a σ-compact one,
modelled on a locally compact space (e.g. a finite-dimensional one) and with Banach model fibre,
the bundle tests form a barrelled space
(`ContMDiffSection.barrelledSpace_compactlySupportedTopology`), so the Banach–Steinhaus theorem
applies to continuous linear maps out of them.

A continuous linear functional `T : BundleTest I F V →L_c[ℝ] ℝ` is a distribution paired with
`V`-valued tests; the space of these functionals carries the topology of uniform convergence on
compact sets of tests, as Mathlib's `Distribution` does. In particular the distributional sections
of a bundle `V` are the functionals on the tests with values in `V* ⊗ |Λ|`, the bundle of
`V`-dual densities, realized as the bundle of continuous linear maps from `V` to the density line
`TauCeti.DensityBundle I M`: this is `TauCeti.BundleDistribution I M F V`. The density factor is
what lets a section `u` of `V` act on such a test `s` without a choice of measure on `M`: the
pairing of `u` with `s` is the density `x ↦ s x (u x)`, to be integrated over `M`.

In a coordinate chart `c` whose source lies over the base set of a trivialization `t` of `V`, a
functional `T` with values in a normed space `W` is read as a native distribution on the chart
target, with values in `F →L[ℝ] W` (`Bundle.Trivialization.chartDistributionCLM`); for real
functionals this is the dual of the model fibre. A real test function `φ` on the chart target
and a vector `v : F` are paired as `T (φ • v)`, where `φ • v` is extended to a bundle test through
the chart and the frame (`Bundle.Trivialization.chartTestCLM`). This is the local representative
through which regularity of distributions on manifolds, for instance local Sobolev regularity, is
defined chart by chart from the Euclidean theory. Since bundle tests are finite sums of such
extended tests (`ContMDiffSection.span_iUnion_range_chartTestSection_eq_top`), a functional is
determined by its local representatives (`TauCeti.BundleTest.ext_chartDistributionCLM`).

The point mass `δ_x ℓ : s ↦ ℓ (s x)` at `x : M`, for a covector `ℓ` on the fibre `V x` or more
generally a continuous linear map `ℓ : V x →L[ℝ] W` (`TauCeti.BundleTest.delta`), vanishes only
when `ℓ` does. Its local representative is the Euclidean point mass at `c x`, with value `ℓ` read
in the frame (`Bundle.Trivialization.chartDistributionCLM_delta_of_mem`), and it is invisible in
charts whose source does not contain `x`
(`Bundle.Trivialization.chartDistributionCLM_delta_of_notMem`).

## Main definitions

* `TauCeti.BundleTest I F V`: the compactly supported smooth sections of `V`, with their test
  topology.
* `TauCeti.BundleTest.ofCompactlySupportedCLE`: compactly supported smooth sections with the
  test topology of any covering family of smooth frames, continuously identified with bundle tests.
* `TauCeti.BundleTest.ofCompactSpace`: on a compact manifold, all smooth sections, linearly
  identified with bundle tests.
* `TauCeti.BundleTest.ofCompactSpaceCLE`: on a compact manifold, the smooth sections with the
  `C^∞` topology of a covering family of smooth frames, continuously identified with the bundle
  tests.
* `Bundle.Trivialization.chartTestCLM`: extension of native test functions on a chart target to
  bundle tests, as a continuous linear map.
* `Bundle.Trivialization.chartTestCLE`: for a chart defined on all of `M`, the same extension as an
  isomorphism of topological vector spaces, whose inverse reads a bundle test in the chart and the
  frame (`Bundle.Trivialization.chartTestCLE_symm_apply`).
* `Bundle.Trivialization.chartLocalizationCLM`: the chart localization of bundle tests, as a
  continuous linear map into the test functions supported in a compact subset of the chart target.
  Bundle tests supported near a compact set in the chart are the chart extensions of their chart
  localizations along a cutoff
  (`Bundle.Trivialization.exists_chartTestCLM_chartLocalizationCLM_eq`).
* `Bundle.Trivialization.chartDistributionCLM`: the local representative of a functional on bundle
  tests, a distribution on the chart target with values in `F →L[ℝ] W`.
* `TauCeti.BundleTest.ext_chartDistributionCLM`: functionals on bundle tests are determined by
  their local representatives.
* `TauCeti.BundleTest.delta`: the point mass at a point with a covector on the fibre.
* `TauCeti.DualDensityTest I M F V`: the bundle tests with values in `V →L[ℝ] |Λ|`.
* `TauCeti.BundleDistribution I M F V`: the distributional sections of `V`, the continuous linear
  functionals on the tests with values in `V →L[ℝ] |Λ|`.

## References

* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III (distributions as
  continuous linear functionals on test functions, and their localization).
* J. J. Duistermaat, J. A. C. Kolk, *Distributions: Theory and Applications*, Birkhäuser, 2010,
  §§16, 19 (distributions on manifolds and densities).
-/

-- The carrier, its instances, `ofCompactlySupported` and the test topology are exposed: the
-- characterizing lemmas below are proved by unfolding them to compactly supported sections, and
-- without exposure their bodies could not be unfolded in those proofs.
@[expose] public noncomputable section

open Bundle Set TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### Bundle tests -/

variable (I F V) in
/-- The **bundle tests** of a smooth vector bundle `V`: its compactly supported smooth sections.
This type synonym of `ContMDiffSection.compactlySupported I F ∞ V` carries the test topology, the
final locally convex topology of the fixed-compact support stages. -/
def BundleTest : Type _ :=
  ContMDiffSection.compactlySupported I F ∞ V

namespace BundleTest

instance : AddCommGroup (BundleTest I F V) :=
  inferInstanceAs (AddCommGroup (ContMDiffSection.compactlySupported I F ∞ V))

instance : Module ℝ (BundleTest I F V) :=
  inferInstanceAs (Module ℝ (ContMDiffSection.compactlySupported I F ∞ V))

variable (I F V) in
/-- A compactly supported smooth section as a bundle test. -/
def ofCompactlySupported :
    ContMDiffSection.compactlySupported I F ∞ V ≃ₗ[ℝ] BundleTest I F V :=
  LinearEquiv.refl ℝ _

instance : CoeFun (BundleTest I F V) fun _ ↦ (x : M) → V x :=
  ⟨fun s ↦ ((ofCompactlySupported I F V).symm s).val⟩

variable [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- The test topology, computed in the preferred trivializations `trivializationAt F V x` over
their base sets. Every covering family of smooth frames gives the same topology
(`TauCeti.BundleTest.instTopologicalSpace_eq_compactlySupportedTopology`). -/
instance instTopologicalSpace : TopologicalSpace (BundleTest I F V) :=
  compactlySupportedTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl

end BundleTest

end TauCeti

end

public noncomputable section

open Bundle Set TopologicalSpace ContMDiffSection ContinuousLinearMap
open scoped ContDiff Manifold Distributions CompactConvergenceCLM

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

namespace BundleTest

@[simp]
theorem coe_ofCompactlySupported (s : ContMDiffSection.compactlySupported I F ∞ V) :
    ⇑(ofCompactlySupported I F V s) = s.val :=
  rfl

/-- A bundle test has compact support. -/
theorem isCompact_tsupport (s : BundleTest I F V) : IsCompact (closure {x | s x ≠ 0}) :=
  (tsupport_def ((ofCompactlySupported I F V).symm s).val).symm ▸
    mem_compactlySupported.1 ((ofCompactlySupported I F V).symm s).property

/-- Bundle tests are determined by their values. -/
@[ext]
theorem ext {s t : BundleTest I F V} (h : ∀ x, s x = t x) : s = t :=
  (ofCompactlySupported I F V).symm.injective <| Subtype.ext <| ContMDiffSection.ext h

@[simp]
theorem add_apply (s t : BundleTest I F V) (x : M) : (s + t) x = s x + t x :=
  rfl

theorem sum_apply {ι : Type*} (u : Finset ι) (s : ι → BundleTest I F V) (x : M) :
    (∑ i ∈ u, s i) x = ∑ i ∈ u, s i x :=
  map_sum (AddMonoidHom.mk' (fun t : BundleTest I F V ↦ t x) fun a b ↦ add_apply a b x) s u

/-- A bundle test coming from the sections supported in a compact set `K` is supported in `K`. -/
theorem tsupport_ofSupportedIn_subset (K : Compacts M) (σ : supportedIn I F ∞ V K) :
    closure {x | ofCompactlySupported I F V (ofSupportedIn K σ) x ≠ 0} ⊆ K := by
  rw [coe_ofCompactlySupported, ofSupportedIn_apply, ← tsupport_def]
  exact mem_supportedIn.1 σ.property

section CompactSpace

variable [CompactSpace M]

end CompactSpace

variable [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

section CompactlySupportedCLE

variable [LocallyCompactSpace E] {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hcover : ∀ x : M, ∃ i, x ∈ U i)

section CompactSpace

variable [CompactSpace M]

end CompactSpace

end CompactlySupportedCLE

instance : IsTopologicalAddGroup (BundleTest I F V) :=
  isTopologicalAddGroup_compactlySupportedTopology (I := I) (n := ∞) _ _ _

instance : ContinuousSMul ℝ (BundleTest I F V) :=
  continuousSMul_compactlySupportedTopology (I := I) (n := ∞) _ _ _

instance : LocallyConvexSpace ℝ (BundleTest I F V) :=
  locallyConvexSpace_compactlySupportedTopology (I := I) (n := ∞) _ _ _

/-- Every fixed-compact support stage includes continuously into the bundle tests. -/
theorem continuous_ofSupportedIn (K : Compacts M) :
    letI := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    Continuous (ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K) :=
  ContMDiffSection.continuous_ofSupportedIn _ _ _ K

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]

/-- The universal property of the test topology: a linear map from bundle tests to a locally
convex real topological vector space is continuous exactly when it is continuous on every
fixed-compact support stage. -/
theorem continuous_iff_continuous_comp (g : BundleTest I F V →ₗ[ℝ] G) :
    letI := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    Continuous g ↔ ∀ K : Compacts M,
      Continuous (g ∘ ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) K) :=
  continuous_compactlySupportedTopology_iff _ _ _
    (g ∘ₗ (ofCompactlySupported I F V).toLinearMap)

/-! ### Point masses -/

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

end BundleTest

end TauCeti

/-! ### Local representatives in charts -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Extending native test functions on the target of a smooth chart `c` to bundle tests through a
bundle frame `t`, by zero outside the chart source (`Bundle.Trivialization.chartTestSection`), as
a continuous linear map for the test topologies. -/
def chartTestCLM : 𝓓(⟨c.target, c.open_target⟩, F) →L[ℝ] BundleTest I F V where
  toLinearMap := (BundleTest.ofCompactlySupported I F V).toLinearMap ∘ₗ
    t.chartTestSection (n := ⊤) c hc hct
  cont := continuous_chartTestSection (n := ⊤) t c hc hct _ _ _

@[simp]
theorem coe_chartTestCLM (φ : 𝓓(⟨c.target, c.open_target⟩, F)) :
    ⇑(t.chartTestCLM c hc hct φ) = (t.chartTestSection (n := ⊤) c hc hct φ).val :=
  (rfl)

/-- On the chart source, the extended test is the inverse frame applied to the value of the test
function in coordinates. -/
theorem chartTestCLM_apply_of_mem (φ : 𝓓(⟨c.target, c.open_target⟩, F)) {x : M}
    (hx : x ∈ c.source) : t.chartTestCLM c hc hct φ x = t.symmL ℝ x (φ (c x)) :=
  t.chartTestSection_apply_of_mem (n := ⊤) c hc hct φ hx

/-- The extended test vanishes outside the chart source. -/
theorem chartTestCLM_apply_of_notMem (φ : 𝓓(⟨c.target, c.open_target⟩, F)) {x : M}
    (hx : x ∉ c.source) : t.chartTestCLM c hc hct φ x = 0 :=
  t.chartTestSection_apply_of_notMem (n := ⊤) c hc hct φ hx

variable [FiniteDimensional ℝ F]

/-- The **local representative** of a functional `T` on bundle tests in a smooth chart `c` and a
bundle frame `t` over its source: the distribution on the chart target, with values in the maps
`F →L[ℝ] W` on the model fibre, that pairs a real test function `φ` with `v : F` as `T (φ • v)`,
the test function `φ • v` being extended to a bundle test through the chart and the frame. -/
def chartDistributionCLM :
    (BundleTest I F V →L_c[ℝ] W) →L[ℝ] 𝓓'(⟨c.target, c.open_target⟩, F →L[ℝ] W) :=
  (TestFunction.dualEquivDistribution : _ ≃L[ℝ] 𝓓'(⟨c.target, c.open_target⟩, F →L[ℝ] W)) ∘L
    (t.chartTestCLM c hc hct).precompCompactConvergenceCLM W

@[simp]
theorem chartDistributionCLM_apply_apply (T : BundleTest I F V →L_c[ℝ] W)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : F) :
    t.chartDistributionCLM c hc hct T φ v =
      T (t.chartTestCLM c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ v) φ)) := by
  simp only [chartDistributionCLM, coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    TestFunction.dualEquivDistribution_apply_apply]
  -- Precomposition is evaluated through the `→L_c` type synonym.
  rfl

end Bundle.Trivialization

/-! ### Chart localizations of bundle tests -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet)
  (ψ : C^∞⟮I, M; ℝ⟯) (L : Compacts E) (hL : (L : Set E) ⊆ c.target)
  (hψ : MapsTo c (tsupport ψ) L)

/-- The **chart localization** `Φ ↦ (ψ Φ) ∘ c⁻¹` of bundle tests, read in the frame `t`
(`Bundle.Trivialization.chartLocalization`), as a continuous linear map into the test functions
supported in the compact set `L`. -/
def chartLocalizationCLM : BundleTest I F V →L[ℝ] 𝓓_{L}(E, F) where
  toLinearMap := t.chartLocalization (n := ⊤) c hc hct ψ L hL hψ ∘ₗ
    (compactlySupported I F ∞ V).subtype ∘ₗ (BundleTest.ofCompactlySupported I F V).symm.toLinearMap
  cont := by
    let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    exact (t.continuous_chartLocalization c hc hct ψ L hL hψ _ _ _
        fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩).comp
      (continuous_val_compactlySupportedTopology (I := I) (n := ∞) _ _ _)

/-- The chart localization of a bundle test `Φ` is the chart localization of its underlying
section. -/
theorem chartLocalizationCLM_apply (Φ : BundleTest I F V) :
    t.chartLocalizationCLM c hc hct ψ L hL hψ Φ =
      t.chartLocalization c hc hct ψ L hL hψ ((BundleTest.ofCompactlySupported I F V).symm Φ).val :=
  (rfl)

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}

section GlobalChart

variable (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
  (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet)
  (hsrc : c.source = univ)

end GlobalChart

end Bundle.Trivialization

/-! ### Functionals are determined by their local representatives -/

namespace TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

end TauCeti.BundleTest

/-! ### Distributional sections -/

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

end TauCeti
