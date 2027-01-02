module

public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing
import ComplexGeometry.Surface.Adjunction.AdjunctionGenus
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionEuler

/-!
# Pairing the integral classes of compact curves
-/

public section

open Module Function Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] (h : finrank ℂ E = 2)

variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

theorem LineCocycle.degreeOnCurve_eq_surfacePairing {ι : Type*} (L : LineCocycle E X ι) :
    L.degreeOnCurve hi = surfacePairing X h (-(surfaceDuality X h L.eulerClass)) (curveClass hi) := by
  rw [LineCocycle.degreeOnCurve_eq_eval_eulerClass, curveClass,
    HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.mapFundamentalClass_def,
    ← complexFundamentalClass_def]
  erw [map_neg (IntegralHomology.map (⟨i,hi.continuous⟩ : C(B,X)) 2),
    map_neg, map_neg, LinearMap.neg_apply, neg_neg, surfacePairing_dual]

variable (he : Topology.IsEmbedding i)
  (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (C : IsSmoothHypersurface ℂ E (range i))

namespace IsSmoothHypersurface

include he hd

theorem curveClass_eq_neg_dual :
    curveClass hi = -(surfaceDuality X h (C.line).eulerClass) := by
  rw [curveClass]
  erw [map_neg, (C.isDefiningSection).surfaceDuality_eulerClass hi he hd h]

/-- The second curve may be parametrized with multiplicities or contained
in the first curve. Only the first map has to be an embedding. -/
theorem intersectionWith_eq_surfacePairing {D : Type} [TopologicalSpace D] [T2Space D]
    [CompactSpace D] [ConnectedSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
    {j : D → X} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) :
    C.intersectionWith hj = surfacePairing X h (curveClass hi) (curveClass hj) := by
  rw [C.curveClass_eq_neg_dual h hi he hd]
  exact (C.line).degreeOnCurve_eq_surfacePairing h hj

theorem selfIntersection_eq_surfacePairing :
    C.selfIntersection hi = surfacePairing X h (curveClass hi) (curveClass hi) :=
  C.intersectionWith_eq_surfacePairing h hi he hd hi

include C in
theorem adjunction_surfacePairing :
    surfacePairing X h (-surfaceDuality X h (canonicalLine E X).eulerClass + curveClass hi)
        (curveClass hi) = 2 * (curveGenus B : ℤ) - 2 := by
  rw [map_add, LinearMap.add_apply, ← (canonicalLine E X).degreeOnCurve_eq_surfacePairing h hi,
    ← C.selfIntersection_eq_surfacePairing h hi he hd]
  exact C.adjunction_genus hi hd

end IsSmoothHypersurface

end ComplexGeometry
