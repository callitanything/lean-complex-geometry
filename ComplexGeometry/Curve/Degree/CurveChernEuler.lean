module

import ComplexGeometry.Curve.Chern.PointChernEvaluation
import ComplexGeometry.Curve.Euler.CurveEulerDegree
import ComplexGeometry.Topology.Cohomology.Support.TopEvaluation
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups
public import ComplexGeometry.Curve.RiemannRoch.EffectiveEulerNumber

/-!
# The exponential Chern class and the Euler class of a holomorphic line

Both are elements of integral singular cohomology with the same
coefficients. Top-degree evaluation detects their exact relation.
-/

public section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

open Singular

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  (L : LineCocycle ℂ B ι)

/-- On a compact connected Hausdorff curve, the first Chern lift evaluates to the negative of the
degree on the fundamental class of `complexHomologicalOrientation B`. This class is
`TauCeti.complexFundamentalClass B`, the negative of `curveFundamentalClass B`. -/
theorem eval_firstChernLift :
    ((complexHomologicalOrientation B).evalFundamentalClass Complex.finrank_real_complex
      integerCoefficients.{0} (ContinuousMap.id B) (integralEvaluationEquiv B 2 L.firstChernLift)).down = -L.degree := by
  rw [HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.mapFundamentalClass_id]
  rw [← complexFundamentalClass_def, singularKronecker_integralEvaluationEquiv]
  exact (L.kronecker_firstChernLift (complexFundamentalClass B)).trans
    L.chernPeriods_complexFundamentalClass

theorem firstChernLift_eq_neg_eulerClass_iff :
    (integralEvaluationEquiv B 2 L.firstChernLift) = -L.eulerClass ↔ L.eulerNumber = L.degree := by
  let ev := (complexHomologicalOrientation B).evalFundamentalClass
    Complex.finrank_real_complex integerCoefficients.{0} (ContinuousMap.id B)
  have he : Function.Injective ev :=
    (bijective_evalFundamentalClass (complexHomologicalOrientation B)
      Complex.finrank_real_complex integerCoefficients.{0}).1
  rw [← he.eq_iff, map_neg]
  have h : (ev (integralEvaluationEquiv B 2 L.firstChernLift)).down = -L.degree := L.eval_firstChernLift
  change ev (integralEvaluationEquiv B 2 L.firstChernLift) = -(ev L.eulerClass) ↔ (ev L.eulerClass).down = L.degree
  rw [← ULift.down_injective.eq_iff, h]
  exact neg_inj.trans eq_comm

theorem firstChernLift_eq_neg_eulerClass_of_section {s : L.sections} (hs : s ≠ 0) :
    (integralEvaluationEquiv B 2 L.firstChernLift) = -L.eulerClass :=
  L.firstChernLift_eq_neg_eulerClass_iff.mpr (L.eulerNumber_eq_degree_of_section hs)

/-- On a compact connected complex curve, the first Chern lift is the negative Euler class. -/
theorem firstChernLift_eq_neg_eulerClass :
    integralEvaluationEquiv B 2 L.firstChernLift = -L.eulerClass :=
  L.firstChernLift_eq_neg_eulerClass_iff.mpr L.eulerNumber_eq_degree

/-- A line on a compact connected complex curve is continuously trivial exactly when its degree is zero. -/
theorem isContinuouslyTrivial_iff_degree_eq_zero :
    L.IsContinuouslyTrivial ↔ L.degree = 0 := by
  rw [← L.firstChernLift_eq_zero_iff, ← (integralEvaluationEquiv B 2).map_eq_zero_iff,
    L.firstChernLift_eq_neg_eulerClass, neg_eq_zero, L.eulerClass_eq_zero_iff_degree_eq_zero]

end ComplexGeometry.LineCocycle
