module

import ComplexGeometry.Manifold.Chart.ChartFunctions
public import Mathlib.Analysis.Complex.RemovableSingularity
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# A removable singularity for maps from a smooth complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {A E : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {a : A}

theorem contMDiffAt_of_punctured_curve {f : A → E}
    (hf : ∀ᶠ z in 𝓝[≠] a, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f z) (hc : ContinuousAt f a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f a := by
  let e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source ℂ a
  have ht : e a ∈ e.target := e.map_source ha
  have hm : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
    simpa only [e.left_inv ha] using (e.continuousAt_symm ht).tendsto
  apply (analyticAt_symm_chart_iff a ha).mp
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · rw [eventually_nhdsWithin_iff] at hf
    filter_upwards [(hm.eventually hf).filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds ht),self_mem_nhdsWithin]
      with z hz hzt hne
    have hn : e.symm z ≠ a := fun he ↦ hne ((e.right_inv hzt).symm.trans (congrArg e he))
    have hh := (analyticAt_symm_chart_iff a (e.map_target hzt)).mpr (hz hn)
    rw [show chartAt ℂ a (e.symm z) = z from e.right_inv hzt] at hh
    exact hh.differentiableAt
  · change Tendsto (f ∘ e.symm) (𝓝 (e a)) (𝓝 (f (e.symm (e a))))
    rw [e.left_inv ha]
    exact hc.tendsto.comp hm

variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ,E) ∞ B]

theorem contMDiffAt_map_of_punctured_curve {f : A → B}
    (hf : ∀ᶠ z in 𝓝[≠] a, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f z) (hc : ContinuousAt f a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f a := by
  let c := chartAt E (f a)
  have ha : f a ∈ c.source := mem_chart_source E (f a)
  have he := isLocalDiffeomorphAt_chartAt ha
  have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (c ∘ f) a := by
    apply contMDiffAt_of_punctured_curve _ (he.contMDiffAt.continuousAt.comp hc)
    filter_upwards [hf,mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (c.open_source.mem_nhds ha))] with z hz hu
    exact (isLocalDiffeomorphAt_chartAt (show f z ∈ (chartAt E (f a)).source from hu)).contMDiffAt.comp z hz
  apply (he.contMDiffAt_localInverse.comp a hh).congr_of_eventuallyEq
  filter_upwards [hc.eventually he.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

end ComplexGeometry
