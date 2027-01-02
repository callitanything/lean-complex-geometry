module

public import ComplexGeometry.Divisor.Multiplicity.MinimalCoefficient
public import ComplexGeometry.Manifold.Function.Basic
import ComplexGeometry.AnalyticSet.Arc.ArcExtension
import ComplexGeometry.Curve.Germ.CurveDivisibility

/-!
# Extending a coefficient on the punctured base

The section of minimal arc order divides every competing section
along the arc. Cancellation off its isolated zeros produces the limit
of the base coefficient.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  {hp : Continuous p} {U V : Opens B} {c : ℂ → M} {b : B}

theorem HasMinimalArcOrder.extend_coefficient {s : L.sectionsOn (fiberTube hp U)}
    (h : HasMinimalArcOrder hp s c) (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (h0 : p (c 0) = b) (hb : b ∈ U) (hm : Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b)
    (i : V ≤ U) (hV : ∀ x ∈ U, x ≠ b → x ∈ V) (hVb : b ∉ V)
    (t : L.sectionsOn (fiberTube hp U)) (f : HolomorphicFunction ℂ V)
    (he : ∀ (x : fiberTube hp U) (y : V), p x.val = y.val → t.val x = f y * s.val x) :
    ∃ g : HolomorphicFunction ℂ U, holomorphicRestrict i g = f := by
  have h0U : p (c 0) ∈ U := by simpa only [h0] using hb
  have hcU : c 0 ∈ fiberTube hp U := h0U
  obtain ⟨g, hg, hquot⟩ := h.exists_quotient hc h0U t
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.arcCoeff s c z ≠ 0 :=
    eventually_ne_zero_of_curveOrderAt_ne_top (L.contMDiffAt_arcCoeff s hcU hc) h.1
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ fiberTube hp U :=
    hc.continuousAt.tendsto.eventually ((fiberTube hp U).isOpen.mem_nhds hcU)
  apply exists_extension_of_punctured_arc hb i hV hVb f hm hg.continuousAt
  filter_upwards [hne, hnear.filter_mono nhdsWithin_le_nhds,
    hquot.filter_mono nhdsWithin_le_nhds] with z hsz hz hq y hy
  have heq : L.arcCoeff t c z = f y * L.arcCoeff s c z := by
    change L.openCoeff t (L.indexAt (c 0)) (c z) =
      f y * L.openCoeff s (L.indexAt (c 0)) (c z)
    rw [L.openCoeff_apply t _ ⟨c z, hz⟩, L.openCoeff_apply s _ ⟨c z, hz⟩]
    have hh := he ⟨c z, hz⟩ y hy
    rw [hh]
    ring
  exact mul_right_cancel₀ hsz (heq.symm.trans hq)

end ComplexGeometry.LineCocycle
