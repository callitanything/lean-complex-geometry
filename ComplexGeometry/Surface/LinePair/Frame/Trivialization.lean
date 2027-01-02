module

import ComplexGeometry.Surface.LinePair.Frame.TotalSpace
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.LinePair.Frame.Columns
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame

/-!
# A smooth trivialization of the line pair
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle Topology
open Filter Set

attribute [local instance] realPair diffPair

local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)
local notation "𝕍" => TotalSpace (ℂ × ℂ) (P L)

theorem pair_trivial_of_square_zero (hz : L.intersectionNumber h L = 0) :
    ∃ (e : ∀ x, (ℂ × ℂ) ≃L[ℂ] P L x)
      (f : Diffeomorph 𝒯 𝒯 (X × ℂ × ℂ) 𝕍 ∞),
      (∀ x z, f (x,z) = ⟨x,e x z⟩) ∧
      ∀ x, det₂ (val₂ L (e x (1,0))) (val₂ L (e x (0,1))) = 1 := by
  obtain ⟨s,t,hd⟩ := frame_of_square_zero h L hz
  let e := fun x ↦ frameEquiv L (s x) (t x) (hd x)
  let f : Diffeomorph 𝒯 𝒯 (X × ℂ × ℂ) 𝕍 ∞ := {
    toFun z := ⟨z.1,e z.1 z.2⟩
    invFun z := (z.proj,(e z.proj).symm z.2)
    left_inv := fun ⟨x,z⟩ ↦ by simp only [ContinuousLinearEquiv.symm_apply_apply]
    right_inv := fun ⟨x,z⟩ ↦ by simp only [ContinuousLinearEquiv.apply_symm_apply]
    contMDiff_toFun := frame_total_smooth L s t hd
    contMDiff_invFun := frame_total_symm_smooth L s t hd }
  refine ⟨e,f,fun _ _ ↦ rfl,fun x ↦ ?_⟩
  simpa only [e, frameEquiv_apply, zero_smul, one_smul, add_zero, zero_add] using hd x

end ComplexGeometry.SurfaceAnalysis
