module

import ComplexGeometry.Fibration.Plane.PlaneTube
import ComplexGeometry.Topology.Cohomology.Rational.InjectiveRationalPullback
import ComplexGeometry.Curve.Topology.CurveHomology
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# A rational first cohomology class on a disc tube is determined by one regular fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include hpr hs e hd ha in
theorem injective_rationalPullback_inclusionInTube
    (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y})) :
    Injective (RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  exact RationalCohomology.injective_pullback_of_surjective_map
    (surjective_rationalHomology_inclusionInTube hp hpr hs e b hd a ha hc)

variable [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))

include hpr hs e hd ha hc in
theorem injective_rationalPullback_tube_curve :
    Injective (RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  apply injective_rationalPullback_inclusionInTube hp hpr hs e b hd a ha
  intro y _
  exact (isConnected_fiber_curve hp hs hc hpr y).isPreconnected

end ComplexGeometry
