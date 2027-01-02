module

public import ComplexGeometry.Surface.AlgebraicDimension.Zero.Classification
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.MinimalModels
public import ComplexGeometry.Surface.MinimalModel.Existence
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Surface.MinimalModel.Reduction
public import ComplexGeometry.Torus.FirstBetti
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.ModelAlternatives
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Combinatorics.SimpleGraph.Init
public import ANNS.ChapterIII.SerreSheafDuality
public import ComplexGeometry.LineBundle.Growth.InitialProducts
public import ComplexGeometry.LineBundle.Root.Cover.BettiCover
public import ComplexGeometry.Sheaf.Duality.Groups.Excess
public import ComplexGeometry.Surface.AlgebraicDimension.ProperPencil
public import ComplexGeometry.Surface.Elliptic.Betti.SphereEulerBetti
public import ComplexGeometry.Surface.Intersection.Curvature.PositiveClass
public import ComplexGeometry.Surface.LinePair.Equation.Energy
public import ComplexGeometry.Surface.Metric.Adjoint.Composition
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.GroupTheory.Transfer
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# Minimal models in algebraic dimension zero and the first Betti number
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open scoped TauCeti.ComplexManifold

theorem MinimalModel.classification_of_algebraicDimension_zero (M : MinimalModel E X) (ha : algebraicDimension E X = 0) :
    (IsClassVII E M.Space ∧ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1) ∨
      (kodairaDimension E X = 0 ∧ canonicalOrder E M.Space = 1 ∧
        ((IsK3Surface E M.Space ∧ firstBettiNumber X = 0) ∨
         (IsComplexTorus E M.Space ∧ firstBettiNumber X = 4))) := by
  rw [M.firstBettiNumber_eq,M.kodairaDimension_eq]
  rcases IsMinimalSurface.classification_of_algebraicDimension_zero M.minimal (M.algebraicDimension_eq_zero ha) with h|h|h
  · exact .inl ⟨h,h.2⟩
  · exact .inr ⟨h.kodairaDimension_eq_zero,h.2.1,.inl ⟨h,h.firstBettiNumber_eq_zero⟩⟩
  · exact .inr ⟨h.hasTorusCover.kodairaDimension_eq_zero,h.canonicalOrder_eq_one,
      .inr ⟨h,h.firstBettiNumber_surface M.finrank⟩⟩

theorem recognition_of_algebraicDimension_zero (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0) :
    Nonempty (MinimalModel E X) ∧ ∀ M : MinimalModel E X,
      (IsClassVII E M.Space ↔ firstBettiNumber X = 1) ∧
      (IsK3Surface E M.Space ↔ firstBettiNumber X = 0) ∧
      (IsComplexTorus E M.Space ↔ firstBettiNumber X = 4) := by
  refine ⟨nonempty_minimalModel d,fun M ↦ ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · intro h;rw [M.firstBettiNumber_eq,h.2.2]
  · intro h
    rcases MinimalModel.classification_of_algebraicDimension_zero M ha with H|⟨_,_,⟨_,h'⟩|⟨_,h'⟩⟩
    · exact H.1
    all_goals rw [h] at h';norm_num at h'
  · intro h;rw [M.firstBettiNumber_eq,h.firstBettiNumber_eq_zero]
  · intro h
    rcases MinimalModel.classification_of_algebraicDimension_zero M ha with ⟨_,_,h'⟩|⟨_,_,H|⟨_,h'⟩⟩
    · rw [h] at h';norm_num at h'
    · exact H.1
    · rw [h] at h';norm_num at h'
  · intro h;rw [M.firstBettiNumber_eq,h.firstBettiNumber_surface M.finrank]
  · intro h
    rcases MinimalModel.classification_of_algebraicDimension_zero M ha with ⟨_,_,h'⟩|⟨_,_,⟨_,h'⟩|H⟩
    · rw [h] at h';norm_num at h'
    · rw [h] at h';norm_num at h'
    · exact H.1

end ComplexGeometry
