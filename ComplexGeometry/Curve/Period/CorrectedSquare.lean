module

import ComplexGeometry.Manifold.Function.CompactSquare
import ComplexGeometry.Curve.Period.RealImage
import ComplexGeometry.Sheaf.Comparison.Real.RealRepresentative
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement

/-!
# Constancy of local primitives on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {U : B → Opens B}

/-- Only the imaginary parts of the cocycle are prescribed. The real parts
may change by real constants on the components of the overlaps. -/
theorem locallyConstant_of_square_cocycle (hu : iSup U = ⊤)
    (g : B → B → ℂ)
    (hg : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (g i) x)
    {z : A (holomorphicAdditiveSheaf ℂ B) U 1}
    (hz : d (holomorphicAdditiveSheaf ℂ B) U 1 z = 0)
    (he : ∀ (W : Opens B) (i j : B) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im = ‖g j v‖ ^ 2 / 2 - ‖g i v‖ ^ 2 / 2) :
    ∃ (V : B → Opens B) (_ : iSup V = ⊤) (r : Refinement (X := TopCat.of B) U V),
      ∀ i, IsLocallyConstant (fun y : V i ↦ g (r.index i) y) := by
  obtain ⟨V,hv,r,f,hf⟩ := exists_imaginary_correction_of_mem_realPeriodImage hu hz
    (by rw [realPeriodImage_eq_top_curve]; exact Submodule.mem_top)
  let G : ∀ i, HolomorphicFunction ℂ (V i) := fun i ↦
    ⟨fun y ↦ g (r.index i) y,fun y ↦
      (hg _ _ (r.le i y.property)).comp y (contMDiff_subtypeVal (U := V i) y)⟩
  refine ⟨V,hv,r,locallyConstant_of_square_corrections hv G f ?_⟩
  intro i j x hi hj
  let W := V i ⊓ V j
  let v : W := ⟨x,hi,hj⟩
  have hx := hf W i j inf_le_left inf_le_right v
  rw [holomorphicEdge_pull,he,Complex.sub_im] at hx
  change ‖g (r.index j) x‖ ^ 2 / 2 - ‖g (r.index i) x‖ ^ 2 / 2 =
    (f j ⟨x,hj⟩).im - (f i ⟨x,hi⟩).im at hx
  change ‖g (r.index i) x‖ ^ 2 / 2 - (f i ⟨x,hi⟩).im =
    ‖g (r.index j) x‖ ^ 2 / 2 - (f j ⟨x,hj⟩).im
  linarith

end ComplexGeometry
