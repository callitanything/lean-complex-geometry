module

public import ComplexGeometry.LineBundle.Frame.FrameIso
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom

/-!
# A base frame identifies the evaluation line and its value over the tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

namespace LineCocycle

variable {E F ι κ : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : LineCocycle F B ι} {K : LineCocycle E X κ}
  (f : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf)
  {U : Opens B} {s : A.sectionsOn U} (hs : ∀ y, s.val y ≠ 0)

/-- Trivialize the source of the evaluation map by a base frame. -/
def evaluationFrameIso (K : LineCocycle E X κ) :
    (((A.pullback hp).homLine K).restrict (fibreTube hp.continuous U)).Iso
      (K.restrict (fibreTube hp.continuous U)) :=
  evaluationAtFrameIso (L := (A.pullback hp).restrict (fibreTube hp.continuous U))
    (K.restrict (fibreTube hp.continuous U)) (s := A.pullbackOn hp U s)
    (fun y ↦ hs (tubeProjection hp.continuous U y))

theorem evaluationFrameIso_apply (x : fibreTube hp.continuous U) :
    (evaluationFrameIso hp hs K).hom.val x = s.val (tubeProjection hp.continuous U x) :=
  evaluationAtFrameIso_apply _ _ x

theorem evaluationFrameIso_sectionsEquiv :
    (evaluationFrameIso hp hs K).sectionsEquiv
      (((A.pullback hp).homLine K).toOpen (fibreTube hp.continuous U) (evaluationHom hp f)) =
      directApp hp f U s := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Iso.sectionsEquiv_apply,evaluationFrameIso_apply,directApp_apply,mul_comm]
  rfl

end LineCocycle

end ComplexGeometry
