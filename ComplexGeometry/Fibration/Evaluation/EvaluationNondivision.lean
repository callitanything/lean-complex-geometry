module

import ComplexGeometry.Fibration.Evaluation.EvaluationFrameIso
import ComplexGeometry.Fibration.DirectImage.Frame.DirectGenerator
import ComplexGeometry.Fibration.Parameter.FiberParameterIso
import ComplexGeometry.Curve.Chart.SingleParameter
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection

/-!
# A line direct image excludes division by the whole Cartier fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

namespace LineCocycle

variable {ι κ : Type*} {E X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [T1Space B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {A : LineCocycle ℂ B ι} {K : LineCocycle E X κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)

/-- This version uses the global fiber equation and allows vertical
components in the zero divisor of the evaluation map. -/
theorem not_divides_evaluationHom (b : B) :
    ¬ DividesSection (fiberDivisorSection hp b) (evaluationHom hp φ.hom) := by
  intro h
  let U := A.domain (A.indexAt b) ⊓ CurveDivisor.domain (CurveDivisor.point b) b
  have hb : b ∈ U := ⟨A.mem_domain b,CurveDivisor.mem_domain _ b⟩
  have hU : U ≤ CurveDivisor.domain (CurveDivisor.point b) b := inf_le_right
  obtain ⟨t,ht,he⟩ := exists_singleParameter_on hb (fun _ hy ↦ (hU hy).1)
  let W := fiberTube hp.continuous U
  let s := A.localFrame (show U ≤ A.domain (A.indexAt b) from inf_le_left)
  have hs : ∀ y, s.val y ≠ 0 := A.localFrame_ne_zero _
  apply not_divides_directApp hp φ s t (hs ⟨b,hb⟩) ((ht.eq_zero_iff _).mpr rfl)
  obtain ⟨e,he'⟩ := exists_fiberParameterIso hp b hU he
  let T := scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)
  have h₀ : DividesSection T
      (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).toOpen W
        (fiberDivisorSection hp b)) := ⟨e.hom,he'⟩
  have h₁ := h₀.trans (h.pullback (contMDiff_subtypeVal (U := W)))
  exact h₁.trans ⟨(evaluationFrameIso hp hs K).hom,evaluationFrameIso_sectionsEquiv hp φ.hom hs⟩

end LineCocycle

end ComplexGeometry
