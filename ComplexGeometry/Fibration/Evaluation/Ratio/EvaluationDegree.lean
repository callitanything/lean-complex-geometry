module

import ComplexGeometry.Fibration.Evaluation.Ratio.IntrinsicRatio
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf

/-!
# Independence of the degree and the cleared class from the direct image presentation

Two local descriptions of the same direct image give the same rational
degree and the same class after clearing the denominators.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory

namespace ComplexGeometry.LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {E ι κ μ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {A : LineCocycle ℂ B κ} {C : LineCocycle ℂ B μ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  (ψ : C.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  {Q R : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))
  (g : ∀ b, HasFiberRatioAt hp (evaluationHom hp ψ.hom) b (R b))

open CurveDivisor

include φ ψ

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
theorem directImage_picardClass_eq : A.picardClass = C.picardClass := by
  exact ((isoEquivModuleIso A C).symm (φ ≪≫ ψ.symm)).picardClass_eq

include ho hc hs h g

theorem evaluationDegree_eq : rationalDegree Q A.degree = rationalDegree R C.degree := by
  have hd : Q = R := evaluationDivisor_eq hp φ ψ ho hc hs h g
  have he : A.degree = C.degree := degree_eq_of_picardClass (directImage_picardClass_eq hp φ ψ)
  rw [hd, he]

omit [ConnectedSpace B] in
omit [T2Space B] in
theorem evaluation_clearedLine_eq :
    (clearedLine A Q).picardClass = (clearedLine C R).picardClass := by
  have hd : Q = R := evaluationDivisor_eq hp φ ψ ho hc hs h g
  subst R
  simp only [clearedLine, picardClass_roundedLine, directImage_picardClass_eq hp φ ψ]

omit [ConnectedSpace B] in
omit [T2Space B] in
theorem evaluation_period_eq :
    commonDenominator Q * orderOf (clearedLine A Q).picardClass =
      commonDenominator R * orderOf (clearedLine C R).picardClass := by
  have hd : Q = R := evaluationDivisor_eq hp φ ψ ho hc hs h g
  rw [evaluation_clearedLine_eq hp φ ψ ho hc hs h g, hd]

end ComplexGeometry.LineCocycle
