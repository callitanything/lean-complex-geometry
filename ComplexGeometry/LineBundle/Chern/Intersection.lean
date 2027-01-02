module

public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionCup
import ComplexGeometry.LineBundle.Euler.UniversalChernSign
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups

/-!
# Intersections with first Chern classes from the continuous exponential sequence

Each first Chern class contributes a minus sign with respect to the Euler
class in these conventions. The two signs cancel in the intersection form.
-/

public section

open CategoryTheory TauCeti Module Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E X B : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable [ConnectedSpace X]

/-- On a connected compact Hausdorff complex surface, the Chern and Euler intersection pairings agree. The two sign changes cancel. -/
theorem surfaceIntersectionForm_firstChernLift (h : finrank ℂ E = 2)
    (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    surfaceIntersectionForm X h (integralEvaluationEquiv X 2 L.firstChernLift)
        (integralEvaluationEquiv X 2 K.firstChernLift) =
      surfaceIntersectionForm X h L.eulerClass K.eulerClass := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  rw [L.firstChernLift_eq_neg_eulerClass_of_connected,
    K.firstChernLift_eq_neg_eulerClass_of_connected, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg]

variable (C : IsSmoothHypersurface ℂ E (range i))

include he hd

theorem LineCocycle.degreeOnCurve_eq_cup_firstChernLift (L : LineCocycle E X ι) :
    L.degreeOnCurve hi =
      surfaceIntersectionForm X (surface_finrank e) (integralEvaluationEquiv X 2 L.firstChernLift)
        (integralEvaluationEquiv X 2 (C.line).firstChernLift) :=
  (L.degreeOnCurve_eq_cup hi he hd e C).trans
    (surfaceIntersectionForm_firstChernLift _ _ _).symm

namespace IsSmoothHypersurface

theorem intersectionWith_eq_cup_firstChernLift {S : Set X} (D : IsSmoothHypersurface ℂ E S) :
    D.intersectionWith hi = surfaceIntersectionForm X (surface_finrank e)
      (integralEvaluationEquiv X 2 (D.line).firstChernLift)
      (integralEvaluationEquiv X 2 (C.line).firstChernLift) :=
  (D.line).degreeOnCurve_eq_cup_firstChernLift hi he hd e C

theorem selfIntersection_eq_cup_firstChernLift :
    C.selfIntersection hi = surfaceIntersectionForm X (surface_finrank e)
      (integralEvaluationEquiv X 2 (C.line).firstChernLift)
      (integralEvaluationEquiv X 2 (C.line).firstChernLift) :=
  C.intersectionWith_eq_cup_firstChernLift hi he hd e C

end IsSmoothHypersurface

end ComplexGeometry
