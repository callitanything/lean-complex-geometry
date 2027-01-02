module

public import ComplexGeometry.Fibration.Evaluation.EvaluationFrameIso
import ComplexGeometry.LineBundle.Canonical.CanonicalOpenJacobian
public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv
public import ComplexGeometry.LineBundle.Canonical.Jacobian

/-!
# Evaluation in the inherited canonical coordinates on a tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

namespace LineCocycle

variable {ι : Type*} {E X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {A : LineCocycle ℂ B ι}
  (f : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  {U : Opens B} {s : A.sectionsOn U} (hs : ∀ y, s.val y ≠ 0)

def canonicalFrameEvaluation :
    (((A.pullback hp).homLine (canonicalLine E X)).restrict (fiberTube hp.continuous U)).Iso
      (canonicalLine E (fiberTube hp.continuous U)) :=
  (evaluationFrameIso hp hs (canonicalLine E X)).trans
    (jacobianIso (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) _))

theorem canonicalFrameEvaluation_apply :
    (canonicalFrameEvaluation hp hs).sectionsEquiv
      (((A.pullback hp).homLine (canonicalLine E X)).toOpen
        (fiberTube hp.continuous U) (evaluationHom hp f)) =
      canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp f U s) := by
  rw [← jacobianIso_subtypeVal_sectionsEquiv,← evaluationFrameIso_sectionsEquiv hp f hs]
  refine Subtype.ext (funext fun z ↦ ?_)
  simp only [canonicalFrameEvaluation,Iso.sectionsEquiv_apply,Iso.trans_hom_apply,mul_assoc]

end LineCocycle

end ComplexGeometry
