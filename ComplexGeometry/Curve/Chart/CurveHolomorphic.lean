module

public import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues
public import ComplexGeometry.Curve.Removable.Countable

/-!
# Testing holomorphic functions by composition with an open surjection

No properness or connectedness of fibres is required for reflection
of holomorphicity. The function downstairs is already specified.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U : Set B} {g : B → ℂ}

include hp e

/-- A regular lift suffices for a local holomorphicity test. -/
theorem contMDiffAt_of_comp_of_surjective_mfderiv {x : M}
    (hx : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (p x) := by
  obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ := exists_local_section_of_surjective_mfderiv e hp hx
  have hσ' := (hsm (p x) hxV).contMDiffAt (V.isOpen.mem_nhds hxV)
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((g ∘ p) ∘ σ) (p x) := by
    have h' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) (σ (p x)) := by
      simpa only [hσ] using h
    exact h'.comp _ hσ'
  apply hc.congr_of_eventuallyEq
  filter_upwards [V.isOpen.mem_nhds hxV] with y hy
  simp [hright y hy]

/-- A holomorphic open surjection onto a curve detects holomorphic functions. -/
theorem contMDiffOn_comp_curve_iff [SecondCountableTopology M]
    (ho : IsOpenMap p) (hs : Surjective p) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) (p ⁻¹' U) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U := by
  constructor
  · intro h
    have hpre : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
    have hc : ContinuousOn g U := by
      intro y hy
      obtain ⟨x, rfl⟩ := hs y
      apply ContinuousAt.continuousWithinAt
      have hg : ContinuousAt (g ∘ p) x :=
        ((h x hy).contMDiffAt (hpre.mem_nhds hy)).continuousAt
      apply (map_mono (m := g) (ho.nhds_le x)).trans
      exact hg
    apply contMDiffOn_curve_of_countable_exception hU hc (countable_criticalValues_curve hp)
    intro y hy hybad
    obtain ⟨x, rfl⟩ := hs y
    have hx : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
      by_contra hn
      exact hybad ⟨x, hn, rfl⟩
    exact (contMDiffAt_of_comp_of_surjective_mfderiv e hp hx
      ((h x hy).contMDiffAt (hpre.mem_nhds hy))).mdifferentiableAt (by simp)
  · intro h
    exact h.comp hp.contMDiffOn (fun _ hx ↦ hx)

end ComplexGeometry
