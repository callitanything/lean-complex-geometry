module

public import ComplexGeometry.LineBundle.Frame.FrameIso
public import ComplexGeometry.LineBundle.Frame.LocalFrame

/-!
# Evaluating a local map of lines on a frame over a larger open
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {U V : Opens X}
  {s : L.sectionsOn U} (hs : ∀ x, s.val x ≠ 0) (i : V ≤ U) (v : K.sectionsOn V)

/-- The homomorphism carrying a given frame to the chosen target section
on a smaller open. -/
def homOnOfFrame : (L.homLine K).sectionsOn V :=
  (evaluationAtFrameIso (K.restrict V) (L := L.restrict V) (s := L.restrictSections i s)
    (fun x ↦ hs (Opens.inclusion i x))).symm.sectionsEquiv v

theorem homOnOfFrame_apply (x : V) :
    (homOnOfFrame hs i v).val x = (s.val (Opens.inclusion i x))⁻¹ * v.val x := by
  unfold homOnOfFrame
  erw [Iso.sectionsEquiv_apply, Iso.symm_hom_apply, evaluationAtFrameIso_apply]
  rfl

theorem homOnOfFrame_ne_zero (hv : ∀ x, v.val x ≠ 0) (x : V) :
    (homOnOfFrame hs i v).val x ≠ 0 := by
  rw [homOnOfFrame_apply]
  exact mul_ne_zero (inv_ne_zero (hs _)) (hv _)

theorem homOnOfFrame_mul (x : V) :
    (homOnOfFrame hs i v).val x * s.val (Opens.inclusion i x) = v.val x := by
  rw [homOnOfFrame_apply, mul_comm _ (v.val x), mul_assoc, inv_mul_cancel₀ (hs _), mul_one]

end LineCocycle

end ComplexGeometry
