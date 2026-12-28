module

public import ComplexGeometry.LineBundle.Canonical.Jacobian

/-!
# Comparison of canonical lines along an unramified image

Only the differential along the given map matters. The ambient map may
have a ramification divisor elsewhere.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {p : X → Y} {i : B → X} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hl : ∀ b, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p (i b))

/-- The determinant of the differential restricted to a map into the unramified locus. -/
def jacobianIsoAlong :
    ((canonicalLine E Y).pullback (hp.comp hi)).Iso ((canonicalLine E X).pullback hi) where
  hom := (jacobianHom hp).pullback hi
  ne_zero := fun b ↦ mapJacobian_ne_zero (hl b) (mem_chart_source E _) (mem_chart_source E _)

theorem jacobianIsoAlong_apply (b : B) :
    (jacobianIsoAlong hp hi hl).hom.val b = mapJacobian E p (i b) (p (i b)) (i b) := rfl

end ComplexGeometry
