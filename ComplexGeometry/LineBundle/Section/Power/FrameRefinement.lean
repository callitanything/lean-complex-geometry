module
public import ComplexGeometry.LineBundle.Section.Power.IntegralFrameTransition
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Refining frames and integral transitions
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  (L : LineCocycle E X ι) {V V' U : X → Opens X} (h : ∀ i, V' i ≤ V i)
  (t : ∀ i, L.sectionsOn (V i))

/-- Frame transitions restrict along a common refinement. -/
theorem frameTransition_refine (i j : X) (y : (V' i ⊓ V' j : Opens X)) :
    frameTransition L (fun i ↦ L.restrictSections (h i) (t i)) i j y =
      frameTransition L t i j (Opens.inclusion (inf_le_inf (h i) (h j)) y) := by
  simp only [frameTransition_apply, restrictSections_apply]

/-- Restricting twice gives the same integral transition on the smaller overlap. -/
theorem refinedIntegralTransition_refine (hVU : ∀ i, V i ≤ U i)
    (z : A (GX (TopCat.of X) ℤ) U 1) (i j : X) (y : (V' i ⊓ V' j : Opens X)) :
    refinedIntegralTransition U V' (fun i ↦ (h i).trans (hVU i)) z i j y =
      refinedIntegralTransition U V hVU z i j (Opens.inclusion (inf_le_inf (h i) (h j)) y) := by
  rfl

end ComplexGeometry.LineCocycle
