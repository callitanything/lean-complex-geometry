module

import ComplexGeometry.Surface.LinePair.Frame.LocalComplement
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.LinePair.Frame.Determinant
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.LinePair.Frame.Convexity
import ComplexGeometry.Surface.LinePair.Frame.SmoothBundle

/-!
# A frame from vanishing square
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

local instance realPair : VectorBundle ℝ (ℂ × ℂ) (P L) :=
  VectorBundle.restrictScalars ℝ ℂ (ℂ × ℂ) (P L)

local instance diffPair : ContMDiffVectorBundle ∞ (ℂ × ℂ) (P L) 𝓘(ℝ,E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ (ℂ × ℂ) (P L) 𝓘(ℂ,E))

theorem frame_of_square_zero (hz : L.intersectionNumber h L = 0) :
    ∃ s t : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L),
      ∀ x, det₂ (val₂ L (s x)) (val₂ L (t x)) = 1 := by
  have hk : (L.power (-1)).eulerClass = -L.eulerClass := by
    rw [L.eulerClass_power]
    simp
  obtain ⟨s,hs⟩ := smooth_pair h L (L.power (-1)) hk hz
  let C := fun x ↦ {v : P L x | det₂ (val₂ L (s x)) (val₂ L v) = 1}
  have hx (x : X) : Convex ℝ (C x) := second_convex L (s x)
  have : IsManifold 𝓘(ℝ,E) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ,E) ∞ X›
  obtain ⟨t,ht⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    𝓘(ℝ,E) (F_fiber := ℂ × ℂ) (n := ⊤) (P L) C hx (fun x ↦ local_second L s x (hs x))
  exact ⟨s,t,ht⟩

end ComplexGeometry.SurfaceAnalysis
