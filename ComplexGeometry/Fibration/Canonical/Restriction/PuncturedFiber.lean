module

public import ComplexGeometry.Divisor.Arc.ArcCoefficient
import ComplexGeometry.Curve.Germ.CurveDivisibility

/-!
# Nonzero restrictions to all nearby punctured fibers

An arc of finite order gives a single point with nonzero section
value over each nearby point other than the center.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {B : Type*} [TopologicalSpace B] {p : M → B}
  {hp : Continuous p} {U V : Opens B} {c : ℂ → M} {b : B}

theorem eventually_arcCoeff_ne_zero (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (hU : p (c 0) ∈ U) {s : L.sectionsOn (fiberTube hp U)}
    (hn : curveOrderAt (L.arcCoeff s c) 0 ≠ ⊤) :
    ∀ᶠ z in 𝓝[≠] 0, L.arcCoeff s c z ≠ 0 := by
  exact eventually_ne_zero_of_curveOrderAt_ne_top (L.contMDiffAt_arcCoeff s hU hc) hn

theorem eventually_nonzero_on_fibers_of_arc (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (h0 : p (c 0) = b) (hU : b ∈ U) (hm : Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b)
    {s : L.sectionsOn (fiberTube hp U)} (hn : curveOrderAt (L.arcCoeff s c) 0 ≠ ⊤) :
    ∀ᶠ a in 𝓝[≠] b, ∃ x : fiberTube hp U, p x.val = a ∧ s.val x ≠ 0 := by
  have hcU : c 0 ∈ fiberTube hp U := by
    change p (c 0) ∈ U
    simpa [h0] using hU
  have htube : ∀ᶠ z in 𝓝[≠] 0, c z ∈ fiberTube hp U :=
    (hc.continuousAt.eventually ((fiberTube hp U).isOpen.mem_nhds hcU)).filter_mono
      nhdsWithin_le_nhds
  rw [← hm, eventually_map]
  filter_upwards [eventually_arcCoeff_ne_zero hc (by simpa [h0] using hU) hn, htube] with z hz hzU
  refine ⟨⟨c z, hzU⟩, rfl, ?_⟩
  intro hs0
  apply hz
  change L.openCoeff s (L.indexAt (c 0)) (c z) = 0
  rw [L.openCoeff_apply s (L.indexAt (c 0)) ⟨c z, hzU⟩]
  simp [hs0]

end ComplexGeometry.LineCocycle
