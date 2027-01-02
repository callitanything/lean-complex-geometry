module

import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeKernel
import ComplexGeometry.Sheaf.Module.Curve.CurveHigherVanishing
import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
public import ComplexGeometry.Sheaf.DirectImage.Edge.BaseEdge
import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeExact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# First cohomology for a proper map to a compact curve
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

open Module
variable (hA : IsCoherent A) (hpr : IsProperMap p)

include hA hpr

/-- The degree-one short exact sequence over a compact curve. -/
theorem IsCoherent.firstExact_curve :
    Function.Injective (moduleBaseEdge hp A) ∧
    Function.Exact (moduleBaseEdge hp A) (moduleFirstEdge hp A) ∧
    Surjective (moduleFirstEdge hp A) :=
  ⟨injective_moduleBaseEdge hp, moduleBaseEdge_exact hp, moduleFirstEdge_surjective hp A
    ((hA.directImage hp hpr).subsingleton_cohomology_curve 2 le_rfl)⟩

theorem IsCoherent.finrank_first_curve :
    finrank ℂ (moduleCohomology A 1) =
      finrank ℂ (moduleCohomology ((holomorphicPushforward hp).obj A) 1) +
      finrank ℂ (moduleCohomology (ComplexGeometry.higherDirectImage hp A 1) 0) := by
  let : CompactSpace X := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  let := hA.finiteDimensional_cohomology 1
  exact finrank_moduleCohomology_one_of_subsingleton hp
    ((hA.directImage hp hpr).subsingleton_cohomology_curve 2 le_rfl)

end ComplexGeometry
