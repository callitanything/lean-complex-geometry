module

public import ComplexGeometry.Manifold.Derivative.MapJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Regular values in equal complex dimensions

Sard's lemma on the real vector space underlying a complex chart shows that
the critical values have measure zero in each target chart. Compactness gives
a finite source atlas. No finite-fiber hypothesis is needed.
-/

public section

open Function Set MeasureTheory IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {φ : M → N}

private theorem restrictScalars_det_eq_zero [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] (A : E →L[ℂ] E) (h : A.det = 0) :
    (A.restrictScalars ℝ).det = 0 := by
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hk
  have hi : Function.Injective (A.restrictScalars ℝ) := LinearMap.ker_eq_bot.mp hk
  have hi' : Function.Injective A := hi
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
  exact LinearMap.ker_eq_bot.mpr hi'

omit [FiniteDimensional ℂ E] [CompactSpace M] in
private theorem chartMap_differentiable (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (p : M) (q : N) {z : E} (hz : z ∈ (chartAt E p).target)
    (hq : φ ((chartAt E p).symm z) ∈ (chartAt E q).source) :
    DifferentiableAt ℂ (chartAt E q ∘ φ ∘ (chartAt E p).symm) z := by
  have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E p).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hz
  have ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E q) (φ ((chartAt E p).symm z)) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hq
  exact (((ht.comp _ hφ.contMDiffAt).comp _ hs).mdifferentiableAt (by simp)).differentiableAt

/-- Regular values include points outside the image. -/
theorem dense_regularValues (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ) :
    Dense {y : N | ∀ x : M, φ x = y → mapJacobian E φ x (φ x) x ≠ 0} := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  borelize E
  let μ : Measure E := Measure.addHaar
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨q, hqU⟩ := hUne
  let F (p : M) : E → E := chartAt E q ∘ φ ∘ (chartAt E p).symm
  let S (p : M) : Set E := {z | z ∈ (chartAt E p).target ∧
    φ ((chartAt E p).symm z) ∈ (chartAt E q).source ∧ jacobian (F p) z = 0}
  have hnull (p : M) : μ (F p '' S p) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun z ↦ (fderiv ℂ (F p) z).restrictScalars ℝ)
    · intro z hz
      exact ((chartMap_differentiable hφ p q hz.1 hz.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · intro z hz
      apply restrictScalars_det_eq_zero
      exact hz.2.2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ (chartAt E p).source) (fun p ↦ (chartAt E p).open_source)
    (by intro x hx; exact mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  let W : Set E := chartAt E q '' ((chartAt E q).source ∩ U)
  have hW : IsOpen W := (chartAt E q).isOpen_image_source_inter hU
  have hWne : W.Nonempty := ⟨chartAt E q q, q, ⟨mem_chart_source E q, hqU⟩, rfl⟩
  by_contra hn
  have hsub : W ⊆ ⋃ p ∈ t, F p '' S p := by
    rintro _ ⟨y, ⟨hyq, hyU⟩, rfl⟩
    have hnot : ¬ ∀ x : M, φ x = y → mapJacobian E φ x (φ x) x ≠ 0 := by
      intro hy
      exact hn ⟨y, hyU, hy⟩
    push Not at hnot
    obtain ⟨x, hxy, hxzero⟩ := hnot
    have hxcover := ht (show x ∈ (Set.univ : Set M) from mem_univ x)
    obtain ⟨p, hp⟩ := mem_iUnion.mp hxcover
    obtain ⟨hpt, hpx⟩ := mem_iUnion.mp hp
    have hqy : φ x ∈ (chartAt E q).source := hxy ▸ hyq
    have hjt := mapJacobian_change_target hφ.contMDiffAt (mem_chart_source E x)
      hqy (mem_chart_source E (φ x))
    have hjs := mapJacobian_change_source hφ.contMDiffAt hpx (mem_chart_source E x) hqy
    have hj : mapJacobian E φ p q x = 0 := by rw [hjs, hjt, hxzero]; simp
    refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpt, ?_⟩⟩
    refine ⟨chartAt E p x, ⟨(chartAt E p).map_source hpx, ?_, ?_⟩, ?_⟩
    · simpa only [(chartAt E p).left_inv hpx] using hqy
    · exact hj
    · simp only [F, comp_apply, (chartAt E p).left_inv hpx, hxy]
  have hzero : μ W = 0 := by
    apply le_antisymm ?_ (zero_le)
    calc
      μ W ≤ μ (⋃ p ∈ t, F p '' S p) := measure_mono hsub
      _ ≤ ∑ p ∈ t, μ (F p '' S p) := measure_biUnion_finset_le t _
      _ = 0 := by simp [hnull]
  exact (hW.measure_pos μ hWne).ne' hzero

/-- Every nonempty open set downstairs contains the image of a regular point. -/
theorem dense_image_regularPoints (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (hs : Surjective φ) :
    Dense (φ '' {x : M | mapJacobian E φ x (φ x) x ≠ 0}) := by
  apply (dense_regularValues hφ).mono
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨x, hy x rfl, rfl⟩

end ComplexGeometry
