module

import ComplexGeometry.Manifold.Chart.CoordinateSections
public import ComplexGeometry.Manifold.Function.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Closed analytic subsets of complex manifolds

The number of local scalar equations may depend on the point. Points of
the complement are included in the local condition.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {M : Type*} [TopologicalSpace M]

/-- Around every point of the ambient space, `S` is the common zero set of finitely many
holomorphic functions. The number of equations can vary with the neighborhood. -/
@[expose] def IsAnalyticSubset (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (S : Set M) : Prop :=
  ∀ p : M, ∃ U : Opens M, p ∈ U ∧ ∃ (n : ℕ) (g : Fin n → HolomorphicFunction E U),
    ∀ x : U, x.val ∈ S ↔ ∀ i, g i x = 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  {S : Set M}

theorem IsAnalyticSubset.isClosed (h : IsAnalyticSubset E S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU,n,g,he⟩ := h x
  obtain ⟨i,hi⟩ := not_forall.mp (mt (he ⟨x,hU⟩).mpr hx)
  obtain ⟨f,hf,hg⟩ := exists_local_representative (g i)
  have hn : f x ≠ 0 := (hf ⟨x,hU⟩).trans_ne hi
  filter_upwards [U.isOpen.mem_nhds hU, (hg x hU).continuousAt.eventually_ne hn] with y hy hy'
  exact fun hys ↦ hy' ((hf ⟨y,hy⟩).trans ((he ⟨y,hy⟩).mp hys i))

theorem IsAnalyticSubset.preimage {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] {f : N → M} (h : IsAnalyticSubset E S)
    (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f) : IsAnalyticSubset F (f ⁻¹' S) := by
  intro x
  obtain ⟨U,hU,n,g,he⟩ := h (f x)
  let V : Opens N := ⟨_, U.isOpen.preimage hf.continuous⟩
  let φ : V → U := fun z ↦ ⟨f z,z.2⟩
  have hφ : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ φ :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (hf.comp contMDiff_subtypeVal)
  exact ⟨V,hU,n,fun i ↦ holomorphicPullback hφ (g i),fun z ↦ he (φ z)⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem IsAnalyticSubset.chart_equations (h : IsAnalyticSubset E S) (p : M) :
    ∃ (n : ℕ) (g : Fin n → E → ℂ), (∀ i, AnalyticAt ℂ (g i) (chartAt E p p)) ∧
      ∀ᶠ y in 𝓝 p, y ∈ S ↔ ∀ i, g i (chartAt E p y) = 0 := by
  obtain ⟨U,hU,n,g,he⟩ := h p
  choose f hf hd using fun i ↦ exists_local_representative (g i)
  have hp := mem_chart_source E p
  refine ⟨n,fun i ↦ f i ∘ (chartAt E p).symm,fun i ↦
    (analyticAt_symm_chart_iff p hp).mpr (hd i p hU),?_⟩
  filter_upwards [U.isOpen.mem_nhds hU, (chartAt E p).open_source.mem_nhds hp] with y hy hy'
  refine (he ⟨y,hy⟩).trans (forall_congr' fun i ↦ ?_)
  rw [comp_apply, (chartAt E p).left_inv hy', show f i y = g i ⟨y,hy⟩ from hf i ⟨y,hy⟩]

omit [FiniteDimensional ℂ E] in
theorem isAnalyticSubset_of_chart_equations
    (h : ∀ p : M, ∃ (n : ℕ) (g : Fin n → E → ℂ), (∀ i, AnalyticAt ℂ (g i) (chartAt E p p)) ∧
      ∀ᶠ y in 𝓝 p, y ∈ S ↔ ∀ i, g i (chartAt E p y) = 0) : IsAnalyticSubset E S := by
  intro p
  obtain ⟨n,g,hg,he⟩ := h p
  have hp := mem_chart_source E p
  have ha : ∀ᶠ y in 𝓝 p, ∀ i, AnalyticAt ℂ (g i) (chartAt E p y) :=
    eventually_all.mpr fun i ↦ ((chartAt E p).continuousAt hp).eventually
      (hg i).eventually_analyticAt
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp (he.and (ha.and
    (eventually_mem_set.mpr ((chartAt E p).open_source.mem_nhds hp))))
  let U : Opens M := ⟨V,hVo⟩
  have hu : U ≤ chartOpen E p := fun y hy ↦ (hV hy).2.2
  choose s hs using fun i ↦ exists_section_of_analytic_on_chart
    (ContinuousLinearEquiv.refl ℂ E) hu (g i) (fun _ hy ↦ (hV hy).2.1 i)
  refine ⟨U,hpV,n,s,fun x ↦ (hV x.2).1.trans (forall_congr' fun i ↦ ?_)⟩
  rw [hs]
  rfl

end ComplexGeometry
