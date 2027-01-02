module

import ComplexGeometry.Surface.LinePair.Modification.Square
import ComplexGeometry.Surface.LinePair.Frame.Trivialization
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.LinePair.Frame.Determinant
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame

/-!
# A modification carrying a smooth frame of the line pair
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

open Bundle
open scoped Bundle
namespace ComplexGeometry.SurfaceAnalysis
universe u
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type u} (L : LineCocycle E X ι)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

attribute [local instance] realPair diffPair
local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)

def HasPairFrame (N : LineCocycle E X ι) : Prop :=
  ∃ (e : ∀ x, (ℂ × ℂ) ≃L[ℂ] P N x)
    (f : Diffeomorph 𝒯 𝒯 (X × ℂ × ℂ) (TotalSpace (ℂ × ℂ) (P N)) ∞),
    (∀ x z, f (x,z) = ⟨x,e x z⟩) ∧
    ∀ x, det₂ (val₂ N (e x (1,0))) (val₂ N (e x (0,1))) = 1

variable [ConnectedSpace X] (h : finrank ℂ E = 2)

theorem exists_framed_modification (hsq : 0 ≤ L.intersectionNumber h L) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (κ : Type u) (B : LineCocycle E Y κ),
      IsModificationOffFinite E p ∧
      structureEulerChar E Y = structureEulerChar E X ∧
      B.intersectionNumber h B = 0 ∧ HasPairFrame B ∧
      B.holomorphicEulerChar = L.holomorphicEulerChar - L.intersectionNumber h L ∧
      (B.power (-1)).holomorphicEulerChar = (L.power (-1)).holomorphicEulerChar := by
  let d : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,h])
  obtain ⟨Y,t,c,t₂,hm,hc,hconn,p,κ,B,hp,ho,hz,h1,h2⟩ :=
    square_zero_transform d L (L.intersectionNumber h L).toNat (Int.toNat_of_nonneg hsq).symm
  rw [Int.toNat_of_nonneg hsq] at h1
  exact ⟨Y,t,c,t₂,hm,hc,hconn,p,κ,B,hp,ho,hz,pair_trivial_of_square_zero h B hz,h1,h2⟩

end ComplexGeometry.SurfaceAnalysis
