module

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import Oka.SteinChartRestriction
import ComplexGeometry.Manifold.Chart.ChartFunctions
import Oka.AnalyticAtlas

/-!
# Open coordinate presentations of the sheaf of holomorphic functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Oka Oka.Grauert

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {U : Opens M}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem analyticAt_of_contMDiffAt {f : F → ℂ} {x : F}
    (h : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ f x) : AnalyticAt ℂ f x := by
  have hd : ContDiffAt ℂ 1 f x := h.contDiffAt.of_le (by simp)
  obtain ⟨V,hV,hf⟩ := hd.contDiffOn le_rfl (by simp)
  exact (hf.differentiableOn (by simp)).analyticAt_of_finiteDimensional hV

theorem holomorphicFunctions_open_presentation {u : M → F} {v : F → M}
    (he : Topology.IsOpenEmbedding (U.carrier.domRestrict u))
    (hu : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ u x)
    (hv : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ v (u x))
    (hi : ∀ x ∈ U, v (u x) = x) :
    Stein.Presentation (onOpen (holomorphicFunctions E M) U) (U.carrier.domRestrict u) := by
  refine ⟨he.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ ↦ 0,fun _ ↦ analyticAt_const,?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ ↦ rfl,fun _ ↦ hz⟩
  · intro V g hg
    have h (x : Stein.Open.up U V) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ u) x.val := by
      obtain ⟨y,hy,e⟩ := x.property
      rw [← e]
      exact (hg y hy).contDiffAt.contMDiffAt.comp y.val (hu y.val y.property)
    let s : HolomorphicFunction E (Stein.Open.up U V) :=
      ⟨(g ∘ u) ∘ Subtype.val,fun x ↦ contMDiffAt_subtype_iff.mpr (h x)⟩
    exact ⟨s,fun _ ↦ rfl⟩
  · intro x V hx s
    obtain ⟨g,hg,ha⟩ := exists_local_representative
      (show HolomorphicFunction E (Stein.Open.up U V) from s)
    have ht : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (v (u x)) := by
      rw [hi x x.property]
      exact ha x.val ⟨x,hx,rfl⟩
    refine ⟨g ∘ v,analyticAt_of_contMDiffAt (ht.comp _ (hv x x.property)),?_⟩
    refine Eventually.of_forall fun y hy ↦ ?_
    have hh := (hg ⟨y.val,⟨y,hy,rfl⟩⟩).symm
    change _ = g (v (u y))
    rw [hi y y.property]
    exact hh

theorem steinOpen_of_presentation_ball {d : ℕ} {u : U → Fin d → ℂ}
    (h : Stein.Presentation (onOpen (holomorphicFunctions E M) U) u)
    {z : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (he : range u = Metric.ball z r) :
    SteinOpen (holomorphicFunctions E M) U := by
  apply ball_stein h z hr
  · exact fun x ↦ he ▸ mem_range_self x
  · intro t ht
    have hs : Metric.closedBall z t ⊆ range u := he.symm ▸ Metric.closedBall_subset_ball ht
    rw [h.embedding.isCompact_iff,image_preimage_eq_of_subset hs]
    exact isCompact_closedBall _ _



end ComplexGeometry
