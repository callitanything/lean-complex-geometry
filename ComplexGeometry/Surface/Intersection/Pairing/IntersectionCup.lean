module

public import ComplexGeometry.Topology.Duality.FourManifold.IntegralProduct
import ComplexGeometry.Surface.Intersection.Euler.EulerCup
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionEuler
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Analytic intersection numbers as integral cup products on a compact complex surface
-/

public noncomputable section

open CategoryTheory TauCeti Module Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E X B : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable (X) in
/-- The intersection pairing in degree two of a compact complex surface. -/
@[expose] def surfaceIntersectionForm (h : finrank ℂ E = 2) :
    LinearMap.BilinForm ℤ ((TopCat.of X).singularCohomology integerCoefficients.{0} ℤ
      integerCoefficients.{0} 2) :=
  intersectionForm (complexFundamentalOrientation X (r := 1) h)
    (real_dimension_of_complex (r := 1) h)

/-- The integral intersection form of a compact Hausdorff complex surface is symmetric. -/
theorem surfaceIntersectionForm_comm (h : finrank ℂ E = 2)
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    surfaceIntersectionForm X h a b = surfaceIntersectionForm X h b a :=
  intersectionForm_comm _ _ _ _

include he hd in
theorem LineCocycle.degreeOnCurve_eq_cup_of_defining (L : LineCocycle E X ι)
    {K : LineCocycle E X κ} {s : K.sections} (hs : IsDefiningSection s (range i))
    (h : finrank ℂ E = 2) :
    L.degreeOnCurve hi = surfaceIntersectionForm X h L.eulerClass K.eulerClass := by
  rw [L.degreeOnCurve_eq_eval_eulerClass hi, surfaceIntersectionForm, intersectionForm_apply]
  have hp := LineCocycle.IsDefiningSection.eval_cup_eulerClass
    (f := (⟨i,hi.continuous⟩ : C(B,X))) (mulRight integerCoefficients.{0})
    (mulRight_one _) hs h hi he hd L.eulerClass
  rw [mulRight_int, HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap] at hp
  exact congrArg ULift.down hp.symm

omit [FiniteDimensional ℂ E] in
theorem surface_finrank (e : E ≃ₗ[ℂ] ℂ × ℂ) : finrank ℂ E = 2 := by
  rw [e.finrank_eq, finrank_prod, finrank_self]

variable (C : IsSmoothHypersurface ℂ E (range i))

include he hd

theorem LineCocycle.degreeOnCurve_eq_cup (L : LineCocycle E X ι) :
    L.degreeOnCurve hi =
      surfaceIntersectionForm X (surface_finrank e) L.eulerClass (C.line).eulerClass :=
  L.degreeOnCurve_eq_cup_of_defining hi he hd (C.isDefiningSection) _

namespace IsSmoothHypersurface

theorem intersectionWith_eq_cup {S : Set X} (D : IsSmoothHypersurface ℂ E S) :
    D.intersectionWith hi = surfaceIntersectionForm X (surface_finrank e)
      (D.line).eulerClass (C.line).eulerClass :=
  (D.line).degreeOnCurve_eq_cup hi he hd e C

theorem selfIntersection_eq_cup :
    C.selfIntersection hi = surfaceIntersectionForm X (surface_finrank e)
      (C.line).eulerClass (C.line).eulerClass :=
  C.intersectionWith_eq_cup hi he hd e C

end IsSmoothHypersurface

end ComplexGeometry
