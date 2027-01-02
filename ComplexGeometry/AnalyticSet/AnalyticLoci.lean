module

public import ComplexGeometry.AnalyticSet.Basic
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Analytic.Constructions
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Analytic loci of holomorphic equations
-/

public section

open Function Set Filter TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {S : Set M}

/-- A Banach-valued equation with finite-dimensional target suffices at
points of a closed set. No equations are needed outside the set. -/
theorem isAnalyticSubset_of_chart_zero (hc : IsClosed S)
    (h : ∀ p ∈ S, ∃ g : E → F, AnalyticAt ℂ g (chartAt E p p) ∧
      ∀ᶠ q in 𝓝 p, q ∈ S ↔ g (chartAt E p q) = 0) : IsAnalyticSubset E S := by
  apply isAnalyticSubset_of_chart_equations
  intro p
  by_cases hp : p ∈ S
  · obtain ⟨g,hg,he⟩ := h p hp
    let n := Module.finrank ℂ F
    let l : F ≃L[ℂ] (Fin n → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
    refine ⟨n,fun i z ↦ l (g z) i,fun i ↦ ?_,?_⟩
    · let e : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact (e.analyticAt _).comp ((l.toContinuousLinearMap.analyticAt _).comp hg)
    filter_upwards [he] with q hq
    rw [hq, ← funext_iff, ← Pi.zero_def, map_eq_zero_iff _ l.injective]
  · refine ⟨1,fun _ _ ↦ 1,fun _ ↦ analyticAt_const,?_⟩
    filter_upwards [hc.isOpen_compl.mem_nhds hp] with q hq
    exact iff_of_false hq fun hh ↦ one_ne_zero (hh 0)

theorem IsAnalyticComplement.isAnalyticSubset {U : Opens M}
    (h : IsAnalyticComplement E F U) : IsAnalyticSubset E (U : Set M)ᶜ := by
  apply isAnalyticSubset_of_chart_zero (F := F) U.isOpen.isClosed_compl
  intro p hp
  obtain ⟨g,hg,he⟩ := h p hp
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with q hq
  exact (not_congr hq).trans not_not

variable [FiniteDimensional ℂ E]

theorem isAnalyticSubset_of_local_zero (hc : IsClosed S)
    (h : ∀ p ∈ S, ∃ g : M → F, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g p ∧
      ∀ᶠ q in 𝓝 p, q ∈ S ↔ g q = 0) : IsAnalyticSubset E S := by
  apply isAnalyticSubset_of_chart_zero (F := F) hc
  intro p hp
  obtain ⟨g,hg,he⟩ := h p hp
  have hx := mem_chart_source E p
  let := FiniteDimensional.completeSpace ℂ F
  refine ⟨g ∘ (chartAt E p).symm, (analyticAt_symm_chart_iff p hx).mpr hg, ?_⟩
  filter_upwards [he, (chartAt E p).open_source.mem_nhds hx] with q hq hq'
  rwa [comp_apply, (chartAt E p).left_inv hq']

theorem isAnalyticSubset_of_closed_discrete (hc : IsClosed S) (hd : IsDiscrete S) :
    IsAnalyticSubset E S := by
  apply isAnalyticSubset_of_chart_zero (F := E) hc
  intro p hp
  obtain ⟨U,hU,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd p hp
  have hpU : p ∈ U := (show p ∈ U ∩ S by rw [he]; exact rfl).1
  have hx := mem_chart_source E p
  refine ⟨fun z ↦ z - chartAt E p p, analyticAt_id.sub analyticAt_const, ?_⟩
  filter_upwards [hU.mem_nhds hpU,(chartAt E p).open_source.mem_nhds hx] with q hq hq'
  rw [sub_eq_zero, (chartAt E p).injOn.eq_iff hq' hx, ← mem_singleton_iff, ← he]
  exact ⟨fun h ↦ ⟨hq,h⟩,And.right⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]
  [T2Space N] {f g : M → N}

theorem isAnalyticSubset_equalizer (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) :
    IsAnalyticSubset E {x | f x = g x} := by
  apply isAnalyticSubset_of_local_zero (F := F) (isClosed_eq hf.continuous hg.continuous)
  intro p hp
  let e := chartAt F (f p)
  have hf' : f p ∈ e.source := mem_chart_source _ _
  have hg' : g p ∈ e.source := (show f p = g p from hp) ▸ hf'
  have h (x : N) (hx : x ∈ e.source) : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f p)) hx
  refine ⟨fun q ↦ e (f q) - e (g q),
    ((h _ hf').comp p (hf p)).sub ((h _ hg').comp p (hg p)),?_⟩
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hf'),
    hg.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hg')] with q hq hq'
  exact ((e.injOn.eq_iff hq hq').symm.trans sub_eq_zero.symm)

theorem isAnalyticSubset_fiber (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (b : N) :
    IsAnalyticSubset E (f ⁻¹' {b}) :=
  isAnalyticSubset_equalizer hf (contMDiff_const (c := b))

end ComplexGeometry
