module

public import ComplexGeometry.AnalyticSet.Basic
import Mathlib.Analysis.Analytic.Constructions
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Finite systems of local equations and operations on analytic subsets
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] {S T : Set M}

theorem isAnalyticSubset_of_finite_chart_equations
    (h : ∀ p : M, ∃ (ι : Type*) (_ : Finite ι) (g : ι → E → ℂ),
       (∀ i, AnalyticAt ℂ (g i) (chartAt E p p)) ∧
       ∀ᶠ y in 𝓝 p, y ∈ S ↔ ∀ i, g i (chartAt E p y) = 0) :
    IsAnalyticSubset E S := by
  apply isAnalyticSubset_of_chart_equations
  intro p
  obtain ⟨ι,hi,g,hg,he⟩ := h p
  let := Fintype.ofFinite ι
  let l := (Fintype.equivFin ι).symm
  refine ⟨_,fun i ↦ g (l i),fun i ↦ hg _,?_⟩
  filter_upwards [he] with y hy
  exact hy.trans ⟨fun H i ↦ H (l i), fun H j ↦ by
    obtain ⟨i,rfl⟩ := l.surjective j
    exact H i⟩

theorem isAnalyticSubset_univ : IsAnalyticSubset E (univ : Set M) := by
  apply isAnalyticSubset_of_chart_equations
  intro p
  exact ⟨0,fun _ _ ↦ 0,fun _ ↦ analyticAt_const,Eventually.of_forall (by simp)⟩

theorem isAnalyticSubset_empty : IsAnalyticSubset E (∅ : Set M) := by
  apply isAnalyticSubset_of_chart_equations
  intro p
  exact ⟨1,fun _ _ ↦ 1,fun _ ↦ analyticAt_const,Eventually.of_forall (by simp)⟩

variable [FiniteDimensional ℂ E]

theorem isAnalyticSubset_of_local_equations {ι : Type*} [Finite ι]
    (h : ∀ p : M, ∃ g : ι → M → ℂ, (∀ i, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) p) ∧
       ∀ᶠ y in 𝓝 p, y ∈ S ↔ ∀ i, g i y = 0) : IsAnalyticSubset E S := by
  apply isAnalyticSubset_of_finite_chart_equations
  intro p
  obtain ⟨g,hg,he⟩ := h p
  have hp := mem_chart_source E p
  refine ⟨ι,inferInstance,fun i ↦ g i ∘ (chartAt E p).symm,
    fun i ↦ (analyticAt_symm_chart_iff p hp).mpr (hg i),?_⟩
  filter_upwards [he,(chartAt E p).open_source.mem_nhds hp] with y hy hy'
  simp only [hy,comp_apply,(chartAt E p).left_inv hy']

theorem IsAnalyticSubset.inter (h : IsAnalyticSubset E S) (k : IsAnalyticSubset E T) :
    IsAnalyticSubset E (S ∩ T) := by
  apply isAnalyticSubset_of_finite_chart_equations
  intro p
  obtain ⟨n,f,hf,he⟩ := h.chart_equations p
  obtain ⟨m,g,hg,hd⟩ := k.chart_equations p
  refine ⟨Fin n ⊕ Fin m,inferInstance,Sum.elim f g,Sum.rec hf hg,?_⟩
  filter_upwards [he,hd] with y hy hy'
  simp only [mem_inter_iff,hy,hy',Sum.forall,Sum.elim_inl,Sum.elim_inr]

theorem IsAnalyticSubset.union (h : IsAnalyticSubset E S) (k : IsAnalyticSubset E T) :
    IsAnalyticSubset E (S ∪ T) := by
  apply isAnalyticSubset_of_finite_chart_equations
  intro p
  obtain ⟨n,f,hf,he⟩ := h.chart_equations p
  obtain ⟨m,g,hg,hd⟩ := k.chart_equations p
  refine ⟨Fin n × Fin m,inferInstance,fun ij z ↦ f ij.1 z * g ij.2 z,
    fun ij ↦ (hf _).mul (hg _),?_⟩
  filter_upwards [he,hd] with y hy hy'
  rw [mem_union,hy,hy']
  simp only [Prod.forall,mul_eq_zero]
  exact ⟨fun h' i j ↦ h'.imp (fun h ↦ h i) (fun h ↦ h j), fun h' ↦
    or_iff_not_imp_left.mpr fun hn j ↦ by
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (h' i j).resolve_left hi⟩

end ComplexGeometry
