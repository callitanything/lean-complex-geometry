module

import ComplexGeometry.Fibration.Evaluation.Power.OrderZeroImage
import ComplexGeometry.Fibration.Evaluation.EvaluationOrder
import ComplexGeometry.Fibration.DirectImage.Adjunction
public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
import ComplexGeometry.Fibration.Evaluation.Ratio.FirstFiberOrder

/-!
# A numerical criterion for a direct image comparison

The forward implication uses only a local generator. Properness
and the connectedness condition enter the converse through descent.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}

variable {a : (A.pullback hp).Hom K} {q : B → ℚ}

include ho hs hpr hconn in
theorem isIso_directMap_iff_fiberRatio_lt_one
    (h : ∀ b, HasFiberRatioAt hp a b (q b)) :
    IsIso (directMap hp a) ↔ ∀ b, q b < 1 := by
  constructor
  · intro ha b
    exact fiberRatio_lt_one_of_isIso_directMap hp ha ho hpr.isClosedMap hs (h b)
  · intro hq
    apply isIso_directMap_of_vertical_order_zero hp ho hs hpr hconn
    intro b
    exact ((h b).order_zero_iff ho hpr.isClosedMap hs).mpr (hq b)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] in
include ho hs in
theorem fiberRatio_lt_one_of_evaluation (hc : IsClosedMap p)
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)
    {b : B} {r : ℚ} (h : HasFiberRatioAt hp (evaluationHom hp φ.hom) b r) :
    r < 1 := by
  apply fiberRatio_lt_one_of_isIso_directMap hp ?_ ho hc hs h
  rw [directMap_evaluationHom]
  infer_instance

end ComplexGeometry.LineCocycle
