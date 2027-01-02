module

import ComplexGeometry.Fibration.Tube.Section.TubeGerm
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Agreement of sections at a non-isolated point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

/-- Equality on a punctured neighborhood implies equality at a
non-isolated point, even for sections over different opens. -/
theorem sectionsOn_eq_of_eventually_nhdsNE {U V : Opens M}
    (s : L.sectionsOn U) (t : L.sectionsOn V) {x : M} [(𝓝[≠] x).NeBot]
    (hx : x ∈ U) (hy : x ∈ V)
    (h : ∀ᶠ y in 𝓝[≠] x, ∃ (hu : y ∈ U) (hv : y ∈ V), s.val ⟨y,hu⟩ = t.val ⟨y,hv⟩) :
    s.val ⟨x,hx⟩ = t.val ⟨x,hy⟩ := by
  have hs := (L.contMDiffAt_openCoeff s hx (L.mem_domain x)).continuousAt
  have ht := (L.contMDiffAt_openCoeff t hy (L.mem_domain x)).continuousAt
  have he : L.openCoeff s (L.indexAt x) =ᶠ[𝓝[≠] x] L.openCoeff t (L.indexAt x) := by
    filter_upwards [h] with y hy'
    obtain ⟨hu,hv,heq⟩ := hy'
    exact (L.openCoeff_apply s _ ⟨y,hu⟩).trans
      ((congrArg (_ * ·) heq).trans (L.openCoeff_apply t _ ⟨y,hv⟩).symm)
  have hval := tendsto_nhds_unique_of_eventuallyEq
    (hs.tendsto.mono_left nhdsWithin_le_nhds)
    (ht.tendsto.mono_left nhdsWithin_le_nhds) he
  have heq := (L.openCoeff_apply s (L.indexAt x) ⟨x,hx⟩).symm.trans
    (hval.trans (L.openCoeff_apply t _ ⟨x,hy⟩))
  exact mul_left_cancel₀ (L.factor_ne_zero (L.mem_domain x) (L.mem_domain x)) heq

end LineCocycle

end ComplexGeometry
