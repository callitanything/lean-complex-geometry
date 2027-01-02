module

import ComplexGeometry.Surface.AlgebraicDimension.Two.MinimalModels
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Surface.AlgebraicDimension.Two.Classification
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.Intersection.Curvature.Periods
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Classification in algebraic dimension two by Kodaira dimension
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle
open scoped ContDiff Manifold RiemannSphere ProjectivePlane
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsMinimalSurface.classification_of_algebraicDimension_two (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2) :
    (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E X ∨ IsEnriquesSurface E X ∨
          IsBiellipticSurface E X ∨ IsComplexTorus E X)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E X) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E X) := by
  rcases hm.classification_of_algebraicDimension_two_or_obstruction ha with
    h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩ | ⟨L,s,hs,c,m,J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  · exact (hJ ((image_numbers hm.dimension X).2.2 X J).symm).elim
  exact (hJ.ne' ((image_numbers m.finrank m.Space).2.2 m.Space J)).elim

theorem MinimalModel.classification_of_algebraicDimension_two (M : MinimalModel E X) (ha : algebraicDimension E X = 2) :
    (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space) := by
  rcases M.classification_of_algebraicDimension_two_or_obstruction ha with
    h | ⟨A,hA,hb⟩ | ⟨J,hJ⟩ | ⟨L,s,hs,c,m,J,hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hA) hb).elim
  · exact (hJ ((image_numbers M.finrank M.Space).2.2 M.Space J).symm).elim
  exact (hJ.ne' ((image_numbers m.finrank m.Space).2.2 m.Space J)).elim

end ComplexGeometry
