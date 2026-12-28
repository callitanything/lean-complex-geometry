module

public import ComplexGeometry.Curve.Chart.CurveHolomorphic
public import ComplexGeometry.Curve.Removable.RemovableCurveMap

/-!
# Descent of maps to a complex curve along an open holomorphic surjection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X B C : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [SecondCountableTopology X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {p : X → B} (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)

include e hp ho hs

theorem contMDiff_of_comp_open_curve {g : B → C}
    (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ p)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g := by
  have hc : Continuous g := (ho.isQuotientMap hp.continuous hs).continuous_iff.mpr h.continuous
  intro y
  let c := chartAt ℂ (g y)
  have hy : g y ∈ c.source := mem_chart_source ℂ (g y)
  have hu := c.open_source.preimage hc
  have hcg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (c ∘ g) (g ⁻¹' c.source) := by
    apply (contMDiffOn_comp_curve_iff e hp ho hs hu).mp
    intro x hx
    exact ((isLocalDiffeomorphAt_chartAt (show (g ∘ p) x ∈ (chartAt ℂ (g y)).source from hx)
      ).contMDiffAt.comp x (h x)).contMDiffWithinAt
  have hd := isLocalDiffeomorphAt_chartAt hy
  have hg := (hcg y hy).contMDiffAt (hu.mem_nhds hy)
  apply (hd.contMDiffAt_localInverse.comp y hg).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually hd.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

theorem existsUnique_descend_to_curve {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)
    (hf : ∀ x y, p x = p y → q x = q y) :
    ∃! g : B → C, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ g ∘ p = q := by
  choose r hr using (show ∀ y, ∃ x, p x = y from hs)
  have he : (q ∘ r) ∘ p = q := funext fun x ↦ hf _ x (hr (p x))
  refine ⟨q ∘ r, ⟨contMDiff_of_comp_open_curve e hp ho hs (by rw [he]; exact hq),he⟩, ?_⟩
  intro g hg
  funext y
  obtain ⟨x,rfl⟩ := hs y
  exact congrFun (hg.2.trans he.symm) x

end ComplexGeometry
