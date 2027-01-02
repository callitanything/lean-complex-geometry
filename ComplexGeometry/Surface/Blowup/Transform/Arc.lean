module

import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# Local lifts of holomorphic maps from curves to a point blow-up

One scalar component divides the other in the curve germ, including
the case in which both germs are zero.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {b : B}

theorem exists_model_factor {f : B → ℂ × ℂ}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f b) :
    ∃ (c : Bool) (g : B → ℂ × ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ g b ∧
      model c ∘ g =ᶠ[𝓝 b] f := by
  have hu := (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).comp b hf
  have hv := (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp b hf
  rcases le_total (curveOrderAt (Prod.fst ∘ f) b) (curveOrderAt (Prod.snd ∘ f) b) with h | h
  · obtain ⟨w,hw,he⟩ := (curveOrderAt_le_iff hu hv).mp h
    refine ⟨false,fun z ↦ ((f z).1,w z),hu.prodMk_space hw,?_⟩
    filter_upwards [he] with z hz
    exact Prod.ext rfl ((mul_comm _ _).trans hz.symm)
  · obtain ⟨w,hw,he⟩ := (curveOrderAt_le_iff hv hu).mp h
    refine ⟨true,fun z ↦ ((f z).2,w z),hv.prodMk_space hw,?_⟩
    filter_upwards [he] with z hz
    exact Prod.ext ((mul_comm _ _).trans hz.symm) rfl

theorem exists_lift_germ {f : B → X} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f b) :
    ∃ g : B → PointBlowup e a, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ g b ∧
      blowdown e a ∘ g =ᶠ[𝓝 b] f := by
  by_cases h : f b = a
  · have hs : f b ∈ (centeredChart e a).source := h.symm ▸ mem_centeredChart_source e a
    obtain ⟨c,g,hg,he⟩ := exists_model_factor ((contMDiffAt_centeredChart e a hs).comp b hf)
    have ht : g b ∈ (coord e a c).target := by
      change (model c ∘ g) b ∈ (centeredChart e a).target
      rw [he.eq_of_nhds]
      exact (centeredChart e a).map_source hs
    refine ⟨(coord e a c).symm ∘ g, (contMDiffAt_coord_symm e a c ht).comp b hg,?_⟩
    filter_upwards [he,hf.continuousAt.eventually
      ((centeredChart e a).open_source.mem_nhds hs)] with w hw hw'
    exact (base_coord_symm e a c (g w)).trans
      ((congrArg (centeredChart e a).symm hw).trans ((centeredChart e a).left_inv hw'))
  · exact ⟨lift e a ∘ f, (contMDiffAt_lift e a h).comp b hf,EventuallyEq.rfl⟩

end PointBlowup

end ComplexGeometry
