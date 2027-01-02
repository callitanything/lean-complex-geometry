module

public import ComplexGeometry.Manifold.Embedding.EmbeddedChart

/-!
# Complex manifold structure on an embedded subset

The manifold structure is supplied locally to avoid imposing a global
choice of charts or a global model for the subset.
-/

public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (F E : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Charts of an embedded subset, one chosen at each point. -/
structure EmbeddedAtlas (S : Set M) where
  chart : S → EmbeddedChart F E S
  mem_source : ∀ a, a.val ∈ (chart a).source

variable {F E} {S : Set M}

namespace EmbeddedAtlas

variable (A : EmbeddedAtlas F E S)

@[expose] def coord (a : S) : OpenPartialHomeomorph S F :=
  (A.chart a).chart a

/-- The charted space on `S` modeled on `F`, using the chart chosen by `A` at each point.
Install `A.chartedSpace` locally when working with this atlas. -/
@[expose, instance_reducible] def chartedSpace : ChartedSpace F S where
  atlas := range A.coord
  chartAt := A.coord
  mem_chart_source := by
    intro x
    exact A.mem_source x
  chart_mem_atlas := by
    intro x
    exact ⟨x, rfl⟩

variable [IsManifold 𝓘(ℂ, E) ∞ M]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem contDiffOn_transition (a b : S) :
    ContDiffOn ℂ ∞ ((A.coord a).symm.trans (A.coord b))
      ((A.coord a).symm.trans (A.coord b)).source := by
  have h : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ∞
      ((A.chart b).toFun ∘ (A.chart a).invFun) ((A.coord a).symm.trans (A.coord b)).source := by
    apply (A.chart b).regular.comp ((A.chart a).regular_inv.mono ?_) ?_
    · intro z hz
      exact hz.1
    · intro z hz
      have he := (A.chart a).chart_symm_val a hz.1
      have hb : (((A.chart a).chart a).symm z).val ∈ (A.chart b).source := hz.2
      rw [he] at hb
      exact hb
  apply h.contDiffOn.congr
  intro z hz
  change (A.chart b).toFun (((A.chart a).chart a).symm z).val = _
  rw [(A.chart a).chart_symm_val a hz.1]
  rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem isManifold :
    letI := A.chartedSpace
    IsManifold 𝓘(ℂ, F) ∞ S := by
  let := A.chartedSpace
  change IsManifold 𝓘(ℂ, F) ∞ S
  apply isManifold_of_contDiffOn 𝓘(ℂ, F) ∞ S
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simpa using A.contDiffOn_transition a b

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem contMDiff_val :
    letI := A.chartedSpace
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : S → M) := by
  let := A.chartedSpace
  change ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : S → M)
  intro x
  rw [contMDiffAt_iff_source]
  have hx : (A.coord x) x ∈ (A.chart x).target := (A.chart x).map_source ⟨A.mem_source x, x.property⟩
  have h := ((A.chart x).regular_inv _ hx).contMDiffAt ((A.chart x).open_target.mem_nhds hx)
  apply h.contMDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds ((A.chart x).open_target.mem_nhds hx)] with z hz
    exact (A.chart x).chart_symm_val x hz
  · exact (A.chart x).chart_symm_val x hx

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem contMDiffAt_iff {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] {f : Y → S} {y : Y} :
    letI := A.chartedSpace
    ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ f y ↔
      ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, E) ∞ (Subtype.val ∘ f) y := by
  let := A.chartedSpace
  change ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ f y ↔ ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, E) ∞ (Subtype.val ∘ f) y
  constructor
  · intro h
    exact A.contMDiff_val.contMDiffAt.comp y h
  · intro h
    rw [contMDiffAt_iff_target]
    refine ⟨?_, ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt
    · have hreg := ((A.chart (f y)).regular _ (A.mem_source (f y))).contMDiffAt
        ((A.chart (f y)).open_source.mem_nhds (A.mem_source (f y)))
      change ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ ((A.chart (f y)).toFun ∘ (Subtype.val ∘ f)) y
      exact hreg.comp y h

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem contMDiff_iff {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] {f : Y → S} :
    letI := A.chartedSpace
    ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ f ↔
      ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, E) ∞ (Subtype.val ∘ f) := by
  let := A.chartedSpace
  change ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ f ↔ ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, E) ∞ (Subtype.val ∘ f)
  exact forall_congr' (fun _ ↦ A.contMDiffAt_iff)

end EmbeddedAtlas

end ComplexGeometry
