module

import ComplexGeometry.Fibration.DirectImage.Criterion
public import ComplexGeometry.LineBundle.Tensor.Evaluation
import ComplexGeometry.Fibration.VerticalDivisor.VerticalPlurigenus
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalCanonicalImage
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus

/-!
# From an identification of the canonical direct image to all powers

The evaluation section and the tensor decomposition are constructed
from the same module isomorphism. The remaining local input is a
presentation of the evaluation section on tubes over the curve.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E M).moduleSheaf)
  {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (q b))

theorem floorDivisor_one_of_evaluation :
    floorDivisor ho hpr.isClosedMap hs h 1 = 0 := by
  ext b
  have hb : q b < 1 := fiberRatio_lt_one_of_evaluation hp ho hs hpr.isClosedMap φ (h b)
  rw [floorDivisor_apply]
  simp [Nat.floor_eq_zero.mpr hb]

variable [T1Space B] (k : ℕ)

def canonicalImageIsoOfEvaluation :
    ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).moduleSheaf ≅
      (holomorphicPushforward hp).obj ((canonicalLine E M).power k).moduleSheaf :=
  verticalCanonicalImageIso hp ho hs hpr hconn h A
    ((A.pullback hp).tensorHomIso (canonicalLine E M)) k

include hconn in
theorem plurigenus_of_evaluation :
    plurigenus E M k =
      Module.finrank ℂ ((A.power k).tensor
        (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).sections := by
  have hK : (canonicalLine E M).picardClass =
      (A.pullback hp).picardClass * ((A.pullback hp).homLine (canonicalLine E M)).picardClass :=
    ((A.pullback hp).tensorHomIso (canonicalLine E M)).picardClass_eq.symm.trans
      (picardClass_tensor _ _)
  exact plurigenus_of_vertical hp ho hs hpr hconn h A hK k

end ComplexGeometry.LineCocycle
