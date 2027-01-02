module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.VanishingPair
public import ComplexGeometry.Surface.Metric.Adjoint.Perturbation
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.LinePair.Modification.Frame
public import ComplexGeometry.Surface.LinePair.Modification.Transform
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Reduction to the perturbed adjoint equation
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open scoped TauCeti.ComplexManifold
theorem classification_or_perturbed (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0) :
    (IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (m : ℕ) (κ : Type) (B : LineCocycle E Y κ),
      IsBlowdownSequence E m p ∧ firstBettiNumber Y = 0 ∧
      B.intersectionNumber hm.dimension B = 0 ∧ HasPairFrame B ∧ NoPairSections B ∧ Adjoint.Perturbed E Y := by
  rcases classification_or_no_sections hm ha with h|⟨Y,t,c,hT,hM,hC,hN,p,m,κ,B,hp,hb,hz,hF,he⟩
  · exact Or.inl h
  exact Or.inr ⟨Y,t,c,hT,hM,hC,hN,p,m,κ,B,hp,hb,hz,hF,he,
    Adjoint.surface_pair_defect hm.dimension hb⟩

end ComplexGeometry.SurfaceAnalysis
