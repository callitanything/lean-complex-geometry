module

public import Oka.SteinCriterion
public import ComplexGeometry.Manifold.Canonical.Coordinates.ChartFrame
public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import Oka.SteinChartRestriction
import ComplexGeometry.Manifold.Chart.CoordinateSections

/-!
# A chart onto the whole model space is Stein
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Oka

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem holomorphicFunctions_chart_presentation (p : M) {d : ℕ}
    (l : E ≃L[ℂ] (Fin d → ℂ)) :
    Stein.Presentation (Grauert.onOpen (holomorphicFunctions E M) (chartOpen E p))
      (fun x : chartOpen E p ↦ l (chartAt E p x.val)) := by
  let U := chartOpen E p
  let u : U → Fin d → ℂ := fun x ↦ l (chartAt E p x.val)
  have he : Topology.IsOpenEmbedding u :=
    l.toHomeomorph.isOpenEmbedding.comp (chartAt E p).isOpenEmbedding_restrict
  refine ⟨he.isEmbedding, ?_, ?_, ?_⟩
  · intro x
    refine ⟨0, fun _ _ ↦ 0, fun _ ↦ analyticAt_const, ?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ hz⟩
  · intro V g hg
    have hv : Stein.Open.up U V ≤ chartOpen E p := Stein.Open.up_le U
    obtain ⟨s, hs⟩ := exists_section_of_analytic_on_chart l hv g (by
      rintro _ ⟨x, hx, rfl⟩
      exact hg x hx)
    exact ⟨s, fun x ↦ hs ⟨x.val.val, ⟨x.val, x.2, rfl⟩⟩⟩
  · intro x V hx s
    have hv : Stein.Open.up U V ≤ chartOpen E p := Stein.Open.up_le U
    obtain ⟨g, hg, heq⟩ := exists_analytic_on_chart_of_section l hv s ⟨x.val, ⟨x, hx, rfl⟩⟩
    exact ⟨g, hg, Eventually.of_forall fun y hy ↦ heq ⟨y.val, ⟨y, hy, rfl⟩⟩⟩

theorem steinOpen_of_chart_target_eq_univ (p : M) (h : (chartAt E p).target = Set.univ) :
    Grauert.SteinOpen (holomorphicFunctions E M) (chartOpen E p) := by
  let d := Module.finrank ℂ E
  let l : E ≃L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let u : chartOpen E p → Fin d → ℂ := fun x ↦ l (chartAt E p x.val)
  have he : Topology.IsOpenEmbedding u :=
    l.toHomeomorph.isOpenEmbedding.comp (chartAt E p).isOpenEmbedding_restrict
  have hu : Surjective u := by
    intro y
    have ht : l.symm y ∈ (chartAt E p).target := by rw [h]; trivial
    refine ⟨⟨(chartAt E p).symm (l.symm y), (chartAt E p).map_target ht⟩, ?_⟩
    change l ((chartAt E p) ((chartAt E p).symm (l.symm y))) = y
    rw [(chartAt E p).right_inv ht, l.apply_symm_apply]
  have hc : Topology.IsClosedEmbedding u := ⟨he.isEmbedding, by rw [range_eq_univ.mpr hu]; exact isClosed_univ⟩
  exact (holomorphicFunctions_chart_presentation p l).closed_stein hc

end ComplexGeometry
