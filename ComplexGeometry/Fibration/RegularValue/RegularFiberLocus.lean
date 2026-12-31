module

public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseParameter
public import ComplexGeometry.Manifold.Modification.ProperDominant

/-!
# Regular points of a level set of a holomorphic map to a curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B} (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include hp hd

theorem hypersurfaceRegularLocus_regularFiber :
    hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b} := by
  ext x
  constructor
  · exact fun hx ↦ hx.1
  · intro hx
    have hpx : p x = b := hx
    obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ :=
      exists_local_section_at_regularPoint hp (hd x hpx)
    have hbV : b ∈ V := hpx ▸ hxV
    have hσb : σ b = x := hpx ▸ hσ
    obtain ⟨c, hc0, hc, hcparam⟩ := exists_curveParameter_inverse b
    refine ⟨hx, curveParameter b ∘ p, ?_, ?_, σ ∘ c, ?_, ?_, ?_⟩
    · have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) (p x) := by
        rw [hpx]
        exact contMDiffAt_curveParameter b
      exact hh.comp x hp.contMDiffAt
    · have hh : ∀ᶠ y in 𝓝 x, p y ∈ (chartAt ℂ b).source := by
        apply hp.continuous.continuousAt.eventually
        rw [hpx]
        exact (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)
      filter_upwards [hh] with y hy
      exact (curveParameter_eq_zero_iff hy).symm
    · simp [hc0, hσb]
    · have hh := (hsm b hbV).contMDiffAt (V.isOpen.mem_nhds hbV)
      have hh' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ σ (c 0) := by simpa [hc0] using hh
      exact hh'.comp 0 hc
    · have hcV : ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ V := by
        apply hc.continuousAt.eventually
        rw [hc0]
        exact V.isOpen.mem_nhds hbV
      have he : ((curveParameter b ∘ p) ∘ (σ ∘ c)) =ᶠ[𝓝 (0 : ℂ)] id := by
        filter_upwards [hcV, hcparam] with z hz hparam
        simpa only [Function.comp_apply, id_eq, hright (c z) hz] using hparam
      exact (analyticOrderAt_congr he).trans analyticOrderAt_id

end ComplexGeometry
