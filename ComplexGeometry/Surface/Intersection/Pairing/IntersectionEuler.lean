module

import ComplexGeometry.Curve.Euler.CurveEulerDegree
import ComplexGeometry.LineBundle.Euler.LineEulerPullback
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.Curve.RiemannRoch.EffectiveEulerNumber

/-!
# Evaluating a line on the homology class of a compact curve
-/

public section

open CategoryTheory TauCeti Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E ι : Type*} {B M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {i : B → M}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

theorem LineCocycle.degreeOnCurve_eq_eval_eulerClass (L : LineCocycle E M ι) :
    L.degreeOnCurve hi =
      ((complexHomologicalOrientation B).evalFundamentalClass Complex.finrank_real_complex
        Singular.integerCoefficients.{0} (⟨i, hi.continuous⟩ : C(B,M)) L.eulerClass).down := by
  rw [LineCocycle.degreeOnCurve, ← LineCocycle.eulerNumber_eq_degree,
    LineCocycle.eulerNumber, LineCocycle.eulerClass_pullback,
    HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap]

namespace IsSmoothHypersurface

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
  {S : Set M} (D : IsSmoothHypersurface ℂ E S) (e : E ≃ₗ[ℂ] ℂ × ℂ)

theorem intersectionWith_eq_eval_eulerClass :
    D.intersectionWith hi =
      ((complexHomologicalOrientation B).evalFundamentalClass Complex.finrank_real_complex
        Singular.integerCoefficients.{0} (⟨i, hi.continuous⟩ : C(B,M)) (D.line).eulerClass).down :=
  (D.line).degreeOnCurve_eq_eval_eulerClass hi

theorem selfIntersection_eq_eulerNumber_normal
    (C : IsSmoothHypersurface ℂ E (range i))
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x)) :
    C.selfIntersection hi = (normalLine hi).eulerNumber :=
  (C.selfIntersection_eq_degree_normal hi hinj).trans
    (normalLine hi).eulerNumber_eq_degree.symm

end IsSmoothHypersurface

end ComplexGeometry
