module

import ComplexGeometry.Topology.Duality.FourManifold.DualEvaluation
public import ComplexGeometry.Curve.Degree.CurveChernPeriod
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionCup
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
import ComplexGeometry.LineBundle.Euler.UniversalChernSign
import ComplexGeometry.Surface.Intersection.Euler.EulerCup

/-!
# The integral dual of a smooth divisor on a compact complex surface

The dual of `eulerClass` is the image of `TauCeti.complexFundamentalClass`.
The dual of `firstChernLift` is `curveClass`, the image of `curveFundamentalClass`.
Both identities hold in integral homology including its torsion subgroup.
-/

@[expose] public noncomputable section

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

variable (X) in
/-- Cap product with the complex fundamental class in the middle degree. -/
def surfaceDuality (h : finrank ℂ E = 2) :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2 ≃ₗ[ℤ]
      IntegralHomology X 2 :=
  integralPoincareDuality (complexFundamentalOrientation X (r := 1) h)
    (real_dimension_of_complex (r := 1) h) 2 2 rfl

include hi he hd

theorem LineCocycle.IsDefiningSection.surfaceDuality_eulerClass
    {L : LineCocycle E X ι} {s : L.sections} (hs : IsDefiningSection s (range i))
    (h : finrank ℂ E = 2) :
    surfaceDuality X h L.eulerClass =
      IntegralHomology.map (⟨i,hi.continuous⟩ : C(B,X)) 2 (complexFundamentalClass B) := by
  apply integralPoincareDuality_eq_of_eval
  intro M a
  refine (LineCocycle.IsDefiningSection.eval_cup_eulerClass
    (f := (⟨i,hi.continuous⟩ : C(B,X))) (mulRight M) (mulRight_one M) hs h hi he hd a).trans ?_
  rw [HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.mapFundamentalClass_def,
    complexFundamentalClass_def]

theorem LineCocycle.IsDefiningSection.surfaceDuality_firstChernLift [ConnectedSpace X]
    {L : LineCocycle E X ι} {s : L.sections} (hs : IsDefiningSection s (range i))
    (h : finrank ℂ E = 2) :
    surfaceDuality X h (integralEvaluationEquiv X 2 L.firstChernLift) = curveClass hi := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  rw [L.firstChernLift_eq_neg_eulerClass_of_connected, map_neg,
    hs.surfaceDuality_eulerClass hi he hd h, curveClass]
  exact (map_neg (IntegralHomology.map (⟨i,hi.continuous⟩ : C(B,X)) 2) _).symm

namespace IsSmoothHypersurface

variable (C : IsSmoothHypersurface ℂ E (range i))

theorem surfaceDuality_eulerClass :
    surfaceDuality X (surface_finrank e) (C.line).eulerClass =
      IntegralHomology.map (⟨i,hi.continuous⟩ : C(B,X)) 2 (complexFundamentalClass B) :=
  (C.isDefiningSection).surfaceDuality_eulerClass hi he hd _

theorem surfaceDuality_firstChernLift [ConnectedSpace X] :
    surfaceDuality X (surface_finrank e)
      (integralEvaluationEquiv X 2 (C.line).firstChernLift) = curveClass hi :=
  (C.isDefiningSection).surfaceDuality_firstChernLift hi he hd _

end IsSmoothHypersurface

end ComplexGeometry
