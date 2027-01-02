module
public import ComplexGeometry.LineBundle.Section.Power.FrameRefinement
public import ComplexGeometry.LineBundle.Section.Power.IntegralFrameTransition
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Flat frames controlled by an integral cocycle
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  (L : LineCocycle E X ι) (U : X → Opens X)
  (z : A (GX (TopCat.of X) ℤ) U 1) (m : ℕ)

/-- Local frames whose transition functions have powers prescribed by one integer cocycle. -/
structure IntegralFlatFrames where
  cover : X → Opens X
  mem : ∀ i, i ∈ cover i
  refines : ∀ i, cover i ≤ U i
  frame : ∀ i, L.sectionsOn (cover i)
  frame_ne_zero : ∀ i (y : cover i), (frame i).val y ≠ 0
  multiplier : ℂ
  multiplier_ne_zero : multiplier ≠ 0
  locally_constant : ∀ i j, IsLocallyConstant (frameTransition L frame i j)
  power_transition : ∀ i j (y : (cover i ⊓ cover j : Opens X)),
    frameTransition L frame i j y ^ m =
      multiplier ^ ((m : ℤ) * refinedIntegralTransition U cover refines z i j y)

namespace IntegralFlatFrames

variable {L U z m} (D : IntegralFlatFrames L U z m)

/-- Restrict the frames to a smaller centered cover while keeping the same multiplier. -/
def refine (W : X → Opens X) (hW : ∀ i, W i ≤ D.cover i) (hmem : ∀ i, i ∈ W i) :
    IntegralFlatFrames L U z m where
  cover := W
  mem := hmem
  refines := fun i ↦ (hW i).trans (D.refines i)
  frame := fun i ↦ L.restrictSections (hW i) (D.frame i)
  frame_ne_zero := fun i y ↦ D.frame_ne_zero i (Opens.inclusion (hW i) y)
  multiplier := D.multiplier
  multiplier_ne_zero := D.multiplier_ne_zero
  locally_constant := by
    intro i j
    have he : frameTransition L (fun i ↦ L.restrictSections (hW i) (D.frame i)) i j =
        frameTransition L D.frame i j ∘ Opens.inclusion (inf_le_inf (hW i) (hW j)) := by
      funext y
      exact frameTransition_refine L hW D.frame i j y
    rw [he]
    exact (D.locally_constant i j).comp_continuous (continuous_subtypeVal.subtype_mk _)
  power_transition := by
    intro i j y
    rw [frameTransition_refine L hW D.frame i j y,
      refinedIntegralTransition_refine hW D.refines z i j y]
    exact D.power_transition i j _

/-- Coefficients of an ambient section in the chosen local frame. -/
def coefficient (s : L.sections) (i : X) (y : D.cover i) : ℂ :=
  s.val y.val / (D.frame i).val y

/-- These coefficients are holomorphic. -/
theorem coefficient_contMDiff (s : L.sections) (i : X) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (D.coefficient s i) := by
  exact (L.restrict (D.cover i)).contMDiff_div (D.frame i) (D.frame_ne_zero i)
    (L.toOpen (D.cover i) s)

/-- A coordinate vanishes exactly where the original section vanishes. -/
theorem coefficient_eq_zero_iff (s : L.sections) (i : X) (y : D.cover i) :
    D.coefficient s i y = 0 ↔ s.val y.val = 0 := by
  simp [coefficient, D.frame_ne_zero i y]

/-- Coefficients change by the frame transition in the same direction. -/
theorem coefficient_change (s : L.sections) (i j : X)
    (y : (D.cover i ⊓ D.cover j : Opens X)) :
    D.coefficient s j (Opens.inclusion inf_le_right y) =
      frameTransition L D.frame i j y * D.coefficient s i (Opens.inclusion inf_le_left y) := by
  rw [frameTransition_apply]
  change s.val y.val / (D.frame j).val (Opens.inclusion inf_le_right y) =
    ((D.frame i).val (Opens.inclusion inf_le_left y) /
      (D.frame j).val (Opens.inclusion inf_le_right y)) *
      (s.val y.val / (D.frame i).val (Opens.inclusion inf_le_left y))
  have hi := D.frame_ne_zero i (Opens.inclusion inf_le_left y)
  have hj := D.frame_ne_zero j (Opens.inclusion inf_le_right y)
  field_simp

end IntegralFlatFrames
end ComplexGeometry.LineCocycle
