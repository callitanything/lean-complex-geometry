module

import ComplexGeometry.Manifold.Flow.Estimate.CompactReturnBound
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalField

/-!
# A period bound at regular and singular values of a fibration
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable [T2Space X]

/-- Above an entire neighborhood of any value, every nonzero return
time on a regular fiber is uniformly separated from zero. The central
fiber can have arbitrary component multiplicities. -/
theorem exists_vertical_period_bound {i : κ} {b : B} (hi : b ∈ R.domain i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b,
      (∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) →
      ∀ γ : ℂ → X, IsHolomorphicTrajectory (verticalField hp hs R U hU e i) γ →
        p (γ 0) = c → ∀ z : ℂ, z ≠ 0 → γ z = γ 0 → δ ≤ ‖z‖ := by
  obtain ⟨δ,hδ,ht⟩ := exists_return_bound_of_proper hp.continuous.isProperMap b
    (V := verticalField hp hs R U hU e i)
    (fun _ hx ↦ holomorphic_verticalField hp hs R U hU e (hx ▸ hi))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht,(R.domain i).isOpen.mem_nhds hi] with c hc hci
  intro hd γ hg h₀
  apply hc (γ 0) h₀ γ hg rfl
  exact verticalField_ne_zero_of_regular hp hs R U hU e (h₀ ▸ hci)
    (fun x hx ↦ hd x (hx.trans h₀))

end ComplexGeometry
