/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/ChartComponent.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.ChangeOfVariables
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Topology.VectorBundle.Trivialization
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft

/-!
# Components of a functional on bundle tests in a chart and a frame

Let `V → M` be a smooth real vector bundle over a smooth manifold modelled on a
finite-dimensional real inner product space `E`, and let `T` be a real continuous linear functional
on the bundle tests `TauCeti.BundleTest I F V`. In a smooth chart `c` and a bundle frame `t` over
its source, `T` has a local representative on the chart target
(`Bundle.Trivialization.chartDistributionCLM`). Its **component along** `v : F`
(`Bundle.Trivialization.chartComponent`) is the complex distribution `φ ↦ T (φ • v)` on the chart
target, the test function `φ • v` being extended to a bundle test through the chart and the frame.

This file computes how the components change with the chart and the frame. For two charts `c`,
`c'` with smooth inverses and frames `t`, `t'`, near a point of the source of the chart transition
`κ = c ∘ c'⁻¹`, the component along `v` in `(t', c')` is

`S'_v = ∑ⱼ gⱼ κ^* S_{bⱼ}`, with `gⱼ = |det Dκ| · bⱼ*(G(c'⁻¹ ·) v)`,

where `S_{bⱼ}` are the components in `(t, c)` along the basis `(bⱼ) = Module.finBasis ℝ F`,
`G = t ∘ t'⁻¹` is the change of frame and `κ^*` is the pullback of distributions
(`Distribution.compCLMOfOpenPartialHomeomorph`)
(`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`). The transition `κ` is smooth with
smooth inverse (`OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn`), and the
coefficients `gⱼ` are smooth on the source of `κ`
(`Bundle.Trivialization.contDiffOn_abs_det_fderiv_mul_coord_coordChangeL`), so near every point
of the source of `κ` the formula holds with globally smooth coefficients
(`Bundle.Trivialization.exists_restrictCLM_chartComponent_eq_sum`). Any property of distributions
at a point that is preserved by pullback, smooth multiples and finite sums, such as local Sobolev
regularity, is therefore independent of the chart and the frame. Microlocal smoothness transfers
in the same way once covectors are transformed by the transpose of `Dκ`.

## The argument

Near `y`, a test function `φ • v` read in the chart `c'` and the frame `t'` is the bundle test
`x ↦ φ(c' x) t'⁻¹(v)`. Over the overlap of the two charts this is `t⁻¹(φ(c' x) G(x) v)`, that is,
the test function `z ↦ φ(κ⁻¹ z) G(c⁻¹ z) v` read in the chart `c` and the frame `t`. Writing `G v`
in the basis `(bⱼ)` and the composition with `κ⁻¹` as the pushforward of test densities along `κ`,
which carries the Jacobian `|det Dκ⁻¹|` (`TestFunction.pushforwardCLM`), gives the formula above.

## Main declarations

* `Bundle.Trivialization.chartComponent`: the component along `v` of the local representative of
  `T` in a chart and a frame, as a complex distribution on the chart target. It is a real
  distribution, fixed by complex conjugation (`Bundle.Trivialization.mapCLM_conj_chartComponent`).
* `Bundle.Trivialization.isVanishingOn_chartComponent`,
  `Bundle.Trivialization.dsupport_chartComponent_inter_target_subset`: the components of `T`
  vanish where `T` does, so over the chart target they are supported in the chart image of the
  support of the functional.
* `Bundle.Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM`: conversely, a
  functional on bundle tests vanishes over the part of a chart where its local representative
  vanishes; so a point of the support of `T` in the chart source is read in the support of the
  component along some vector of a basis of the model fibre
  (`Bundle.Trivialization.exists_mem_dsupport_chartComponent`).
* `Bundle.Trivialization.chartTestCLM_eq_sum_chartTestCLM`: the change of chart and frame for test
  functions.
* `Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`: the change of chart and frame for the
  components.
* `Bundle.Trivialization.contDiffOn_abs_det_fderiv_mul_coord_coordChangeL`: the smoothness of the
  coefficients.
* `Bundle.Trivialization.exists_restrictCLM_chartComponent_eq_sum`: the change of chart and frame
  near a point, with globally smooth coefficients.
* `Bundle.Trivialization.complexChartComponent`: for a bundle with fibre `ℂ`, the complex
  distribution `S₁ - i Sᵢ` assembled from the components along `1` and `i`. On the extension of a
  complex test function `f`, `T` is the real part of its pairing with `f`
  (`Bundle.Trivialization.re_complexPairing_complexChartComponent`), and every component is the
  real part of a complex multiple of it
  (`Bundle.Trivialization.chartComponent_eq_mapCLM_smul_complexChartComponent`).
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Complex Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

/-! ### Changes of chart and frame for test functions -/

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
  {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source} {hct : c.source ⊆ t.baseSet}
  {t' : Trivialization F (π F V)} [MemTrivializationAtlas t'] {c' : OpenPartialHomeomorph M E}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source} {hct' : c'.source ⊆ t'.baseSet}

/-- **Change of chart and frame for test functions.** Let `φ` be a test function supported in an
open set `B` of the source of the chart transition `κ = c ∘ c'⁻¹`, and let `gⱼ` be smooth functions
and `wⱼ` vectors of `F` with `|det Dκ| G(c'⁻¹ ·) v = ∑ⱼ gⱼ wⱼ` on `B`, where `G = t ∘ t'⁻¹` is the
change of frame. Then the bundle test `φ • v` read in `(t', c')` is the sum of the bundle tests
`(κ_* (gⱼ φ)) • wⱼ` read in `(t, c)`, where `κ_*` is the pushforward of test densities
(`TestFunction.pushforwardCLM`). -/
theorem chartTestCLM_eq_sum_chartTestCLM {ι : Type*} [Fintype ι] (v : F) (w : ι → F)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    {g : ι → E → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgB : ∀ y ∈ B, |(fderiv ℝ (c'.symm.trans c) y).det| • t'.coordChangeL ℝ t (c'.symm y) v =
      ∑ j, g j y • w j) (φ : 𝓓(B, ℝ)) :
    t'.chartTestCLM c' hc' hct'
        (TestFunction.postcompCLM (toSpanSingleton ℝ v) (TestFunction.monoCLM ℝ φ)) =
      ∑ j, t.chartTestCLM c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ (w j))
        (TestFunction.pushforwardCLM (c'.symm.trans c) he he' hB hBc
          (TestFunction.smulLeftCLM _ _ _ (g j) φ))) := by
  have hφ (y : E) (hy : y ∉ (B : Set E)) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)
  have hmono : ⇑(TestFunction.monoCLM ℝ φ : 𝓓(⟨c'.target, c'.open_target⟩, ℝ)) = φ := by
    simp [show B ≤ ⟨c'.target, c'.open_target⟩ from fun _ hy ↦ (hB hy).1]
  rw [← map_sum]
  refine BundleTest.ext fun x ↦ ?_
  by_cases hx' : x ∈ c'.source
  · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx']
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply, hmono]
    by_cases hx : x ∈ c.source
    · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx, _root_.sum_apply]
      have hκs : c' x ∈ (c'.symm.trans c).source := by
        simpa [c'.left_inv hx'] using ⟨c'.map_source hx', hx⟩
      have hκx : (c'.symm.trans c) (c' x) = c x := by simp [c'.left_inv hx']
      simp only [TestFunction.postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply,
        ← hκx, TestFunction.pushforwardCLM_apply_of_mem_source _ hκs,
        TestFunction.smulLeftCLM_apply_apply (hg _), smul_eq_mul]
      by_cases hB' : c' x ∈ B
      · have hne := abs_ne_zero.2
          ((c'.symm.trans c).det_fderiv_ne_zero_of_contDiffOn he he' (by simp) hκs)
        have hgx := hgB _ hB'
        rw [c'.left_inv hx'] at hgx
        -- The Jacobians cancel, and the `gⱼ wⱼ` reassemble `|det Dκ| G x v`.
        have hsum : ∑ j, (|(fderiv ℝ (c'.symm.trans c) (c' x)).det|⁻¹ *
            (g j (c' x) * φ (c' x))) • w j = φ (c' x) • t'.coordChangeL ℝ t x v := by
          rw [← inv_smul_smul₀ hne (t'.coordChangeL ℝ t x v), hgx, Finset.smul_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, smul_smul]
          congr 1
          ring
        rw [hsum, map_smul, map_smul, t.symmL_coordChangeL ℝ t' ⟨hct' hx', hct hx⟩]
      · simp [hφ _ hB']
    · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx]
      have hB' : c' x ∉ B := fun h ↦ hx (by simpa [c'.left_inv hx'] using (hB h).2)
      simp [hφ _ hB']
  · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx']
    by_cases hx : x ∈ c.source
    · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx, _root_.sum_apply]
      have hκt : c x ∉ (c'.symm.trans c).target := fun h ↦
        hx' (by simpa [c.left_inv hx] using h.2)
      simp [TestFunction.pushforwardCLM_apply_of_notMem _ hκt]
    · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

/-- The **component along `v`** of the local representative of a real functional `T` on bundle
tests in the chart `c` and the frame `t`: the complex distribution `φ ↦ T (φ • v)` on the chart
target, the test function `φ • v` being extended to a bundle test through the chart and the
frame. -/
def chartComponent (T : BundleTest I F V →L_c[ℝ] ℝ) (v : F) :
    𝓓'(⟨c.target, c.open_target⟩, ℂ) :=
  mapCLM (ofRealCLM ∘L ContinuousLinearMap.apply ℝ ℝ v) (t.chartDistributionCLM c hc hct T)

@[simp]
theorem chartComponent_apply (T : BundleTest I F V →L_c[ℝ] ℝ) (v : F)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) :
    t.chartComponent c hc hct T v φ =
      (T (t.chartTestCLM c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ v) φ)) : ℂ) := by
  simp [chartComponent]

@[simp]
theorem chartComponent_zero (v : F) :
    t.chartComponent c hc hct (0 : BundleTest I F V →L_c[ℝ] ℝ) v = 0 := by
  ext φ
  simp

/-- The components along a basis of the model fibre determine all components: the component along
`v` is the combination of those along `b i` with the coordinates of `v`. -/
theorem chartComponent_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)
    (T : BundleTest I F V →L_c[ℝ] ℝ) (v : F) :
    t.chartComponent c hc hct T v = ∑ i, (b.repr v i : ℂ) • t.chartComponent c hc hct T (b i) := by
  ext φ
  simp only [chartComponent_apply, sum_apply, smul_apply, smul_eq_mul,
    ← chartDistributionCLM_apply_apply]
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, ofReal_sum, ofReal_mul]

/-! ### Changes of chart and frame -/

section Transition

variable {t c hc hct}
variable {t' : Trivialization F (π F V)} [MemTrivializationAtlas t']
  {c' : OpenPartialHomeomorph M E}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source} {hct' : c'.source ⊆ t'.baseSet}

/-- **Change of chart and frame for the components.** Let `B` be an open set in the source of the
chart transition `κ = c ∘ c'⁻¹`, and `gⱼ` smooth functions equal on `B` to
`|det Dκ| · bⱼ*(G(c'⁻¹ ·) v)`, where `G = t ∘ t'⁻¹` is the change of frame and `(bⱼ)` the basis
`Module.finBasis ℝ F`. Then on `B` the component along `v` in `(t', c')` is `∑ⱼ gⱼ κ^* S_{bⱼ}`,
where `S_{bⱼ}` are the components in `(t, c)` and `κ^*` is the pullback of distributions. -/
theorem restrictCLM_chartComponent_eq_sum (T : BundleTest I F V →L_c[ℝ] ℝ) (v : F)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    {g : Fin (Module.finrank ℝ F) → E → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgB : ∀ j, ∀ y ∈ B, g j y = |(fderiv ℝ (c'.symm.trans c) y).det| *
      (Module.finBasis ℝ F).coord j (t'.coordChangeL ℝ t (c'.symm y) v)) :
    (restrictCLM (t'.chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      ∑ j, smulLeftCLM _ _ _ (g j) (compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        (t.chartComponent c hc hct T (Module.finBasis ℝ F j))) := by
  ext φ
  simp only [restrictCLM_apply, chartComponent_apply, _root_.sum_apply, smulLeftCLM_apply_apply,
    compCLMOfOpenPartialHomeomorph_apply]
  rw [← Complex.ofReal_sum, ← map_sum,
    chartTestCLM_eq_sum_chartTestCLM (hc := hc) (hct := hct) v (Module.finBasis ℝ F) he he' hB hBc
      hg (fun y hy ↦ by
        simp only [hgB _ y hy, mul_smul, ← Finset.smul_sum, Module.Basis.coord_apply,
          Module.Basis.sum_repr]) φ]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
include hct hct' in
/-- The coefficient `z ↦ |det Dκ(z)| bⱼ*(G(c'⁻¹ z) v)` of the change of chart and frame is smooth
on the source of the transition `κ = c ∘ c'⁻¹`, where `G = t ∘ t'⁻¹` is the change of frame. -/
theorem contDiffOn_abs_det_fderiv_mul_coord_coordChangeL
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    (hcs' : ContMDiffOn 𝓘(ℝ, E) I ∞ c'.symm c'.target) (v : F) (j : Fin (Module.finrank ℝ F)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ |(fderiv ℝ (c'.symm.trans c) z).det| *
      (Module.finBasis ℝ F).coord j (t'.coordChangeL ℝ t (c'.symm z) v))
      (c'.symm.trans c).source := by
  set κ := c'.symm.trans c
  have hdet := κ.contDiffOn_abs_det_fderiv_of_contDiffOn (m := ⊤) (by simp) he he'
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ (t'.coordChangeL ℝ t (c'.symm z) : F →L[ℝ] F))
      κ.source :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_coordChangeL (IB := I) t' t).comp
      (hcs'.mono fun z hz ↦ hz.1) fun z hz ↦
        ⟨hct' (c'.map_target hz.1), hct hz.2⟩)
  have hcoord := (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)).contDiff
    (n := (⊤ : ℕ∞))
  exact hdet.mul (hcoord.comp_contDiffOn (hG.clm_apply contDiffOn_const))

/-- **Change of chart and frame near a point.** Every point `y` of the source of the chart
transition `κ = c ∘ c'⁻¹` has an open neighbourhood `B` in the source of `κ` and smooth functions
`gⱼ` on `E` such that on `B` the component along `v` in `(t', c')` is `∑ⱼ gⱼ κ^* S_{bⱼ}`, where
`S_{bⱼ}` are the components in `(t, c)` along the basis `(bⱼ) = Module.finBasis ℝ F` and `κ^*` is
the pullback of distributions. On `B`, `gⱼ = |det Dκ| · bⱼ*(G(c'⁻¹ ·) v)` for the change of frame
`G = t ∘ t'⁻¹` (`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`). -/
theorem exists_restrictCLM_chartComponent_eq_sum
    (hcs' : ContMDiffOn 𝓘(ℝ, E) I ∞ c'.symm c'.target)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    (T : BundleTest I F V →L_c[ℝ] ℝ) (v : F) {y : E} (hy : y ∈ (c'.symm.trans c).source) :
    ∃ (B : Opens E) (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
      (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
      (g : Fin (Module.finrank ℝ F) → E → ℝ) (_ : ∀ j, ContDiff ℝ ∞ (g j)), y ∈ B ∧
      (restrictCLM (t'.chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
        ∑ j, smulLeftCLM _ _ _ (g j) (compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
          (t.chartComponent c hc hct T (Module.finBasis ℝ F j))) := by
  -- A neighbourhood `B` of `y` with compact closure in the source of the transition.
  obtain ⟨W, hWo, hyW, hWs, hWc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    (c'.symm.trans c).open_source (singleton_subset_iff.2 hy)
  have hB : W ⊆ (c'.symm.trans c).source := subset_closure.trans hWs
  -- Globally smooth coefficients agreeing with those of the change of chart and frame on `B`.
  choose g hg _ _ _ hgf using fun j ↦
    (contDiffOn_abs_det_fderiv_mul_coord_coordChangeL (hct := hct) (hct' := hct') he he' hcs' v
      j).exists_contDiff_eventuallyEq_on_isCompact hWc (c'.symm.trans c).open_source hWs
  exact ⟨⟨W, hWo⟩, hB, fun z hz ↦ ((c'.symm.trans c).map_source (hB hz)).1, g, hg,
    singleton_subset_iff.1 hyW, restrictCLM_chartComponent_eq_sum T v he he' hB _ hg
      fun j z hz ↦ (hgf j z (subset_closure hz)).eq_of_nhds⟩

end Transition

end Bundle.Trivialization

/-! ### Vanishing read in a chart -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

end Bundle.Trivialization

/-! ### Supports read in a chart -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

end Bundle.Trivialization

/-! ### The complex component of a functional on a bundle with fibre `ℂ` -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℂ V)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I] [IsManifold I ∞ M]
  (t : Trivialization ℂ (π ℂ V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

end Bundle.Trivialization

/-! ### Line bundles -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℝ V)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V I]
  (t : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

end Bundle.Trivialization
