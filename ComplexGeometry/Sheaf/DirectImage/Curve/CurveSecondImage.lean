module

public import ComplexGeometry.Sheaf.DirectImage.Curve.SecondImageEdge
public import ComplexGeometry.Sheaf.Module.Curve.CurveHigherVanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Degree two over a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} [CompactSpace B]

variable (hA : IsCoherent A) (hpr : IsProperMap p)

include hA hpr in
theorem IsCoherent.surjective_moduleSecondEdge_curve :
    Surjective (moduleSecondEdge hp A) :=
  surjective_moduleSecondEdge hp
    (fun k ↦ (hA.directImage hp hpr).subsingleton_cohomology_curve (k+2) (by omega))
    ((hA.higherDirectImage hp hpr 1).subsingleton_cohomology_curve 2 le_rfl)

/-- Leray in degree two over a compact curve when the second direct image vanishes. -/
def IsCoherent.secondDirectImageEquiv_curve (hz : IsZero (ComplexGeometry.higherDirectImage hp A 2)) :
    moduleCohomology A 2 ≃ₗ[ℂ] moduleCohomology (ComplexGeometry.higherDirectImage hp A 1) 1 :=
  secondDirectImageEquiv hp
    (fun k ↦ (hA.directImage hp hpr).subsingleton_cohomology_curve (k+2) (by omega)) hz

end ComplexGeometry
