module

import ComplexGeometry.Surface.LinePair.Modification.HighPower
import ComplexGeometry.Surface.AlgebraicDimension.Zero.LinePairAlternative
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.LinePair.Modification.Frame
public import ComplexGeometry.Surface.LinePair.Modification.Transform
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.AlgebraicDimension.Zero.ResidualCase
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame
import ComplexGeometry.Surface.LinePair.Frame.Trivialization
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownLength
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The reduction to four vanishing section spaces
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

variable (e : E ≃L[ℂ] ℂ × ℂ) (L : LineCocycle E X ι)
open TauCeti Bundle
open scoped Bundle
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
attribute [local instance] realPair diffPair

theorem empty_transform (m : ℕ)
    (hsq : L.intersectionNumber (finrank_eq_two e) L = m) (hv : NoPairSections L) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (κ : Type) (B : LineCocycle E Y κ),
      IsBlowdownSequence E m p ∧
      B.intersectionNumber (finrank_eq_two e) B = 0 ∧ NoPairSections B := by
  induction m generalizing X ι with
  | zero =>
    exact ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      id,ι,L,IsBlowdownSequence.refl E X,by simpa using hsq,hv⟩
  | succ m ih =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let A := transformLine e x L 1
    have hq : A.intersectionNumber (finrank_eq_two e) A = m := by
      rw [show A = transformLine e x L 1 from rfl,intersectionNumber_transformLine,hsq]
      omega
    obtain ⟨Y,t,c,t₂,hm,hc,hconn,p,κ,B,hp,hz,hu⟩ := ih A hq (transformed_empty e x L hv)
    refine ⟨Y,t,c,t₂,hm,hc,hconn,blowdown e x ∘ p,κ,B,?_,hz,hu⟩
    rw [Nat.add_comm]
    exact (IsBlowdownSequence.one (isPointBlowdown e x)).comp hp

theorem classification_or_no_sections (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0) :
    (IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (m : ℕ) (κ : Type) (B : LineCocycle E Y κ),
      IsBlowdownSequence E m p ∧ firstBettiNumber Y = 0 ∧
      B.intersectionNumber hm.dimension B = 0 ∧ HasPairFrame B ∧ NoPairSections B := by
  rcases classification_or_vanishing hm ha with hc|⟨hb,hq,_,h₂,_,_,_⟩
  · exact Or.inl hc
  right
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  let : FiniteDimensional ℂ (holomorphicCohomology E X 2) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 2
  have : Subsingleton (holomorphicCohomology E X 1) := finrank_zero_iff.mp hq
  have : Subsingleton (holomorphicCohomology E X 2) := finrank_zero_iff.mp h₂
  obtain ⟨D,hD⟩ := integral_positive (M:=X) hm.dimension
  obtain ⟨n,hn,hl⟩ := empty_high_power hm.dimension D ha hD
  let f : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,hm.dimension])
  obtain ⟨Y,t,c,t₂,hM,hc,hconn,p,κ,B,hp,hz,hu⟩ :=
    empty_transform f (D.power n) _ (Int.toNat_of_nonneg hn.le).symm hl
  exact ⟨Y,t,c,t₂,hM,hc,hconn,p,_,κ,B,hp,hp.bettiNumbers.1.trans hb,hz,
    pair_trivial_of_square_zero hm.dimension B hz,hu⟩

end ComplexGeometry.SurfaceAnalysis
