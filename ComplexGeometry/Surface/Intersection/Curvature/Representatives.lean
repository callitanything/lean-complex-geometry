module

import ComplexGeometry.Surface.LinePair.Frame.Euler
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.EulerCriterion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Smooth representatives of an orthogonal pair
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

open scoped Bundle
variable {κ : Type*} (K : LineCocycle E X κ)

theorem smooth_orthogonal_pair
    (hz : L.intersectionNumber h K = 0) :
    ∃ s : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (L.bundleCore.Fiber ×ᵇ K.bundleCore.Fiber),
      ∀ x, s x ≠ 0 := by
  let W := L.bundleCore.Fiber ×ᵇ K.bundleCore.Fiber
  have : IsManifold 𝓘(ℝ,E) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ,E) ∞ X›
  let : VectorBundle ℝ (ℂ × ℂ) W := VectorBundle.restrictScalars ℝ ℂ (ℂ × ℂ) W
  have : ContMDiffVectorBundle ∞ (ℂ × ℂ) W 𝓘(ℝ,E) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ (ℂ × ℂ) W 𝓘(ℂ,E))
  have he := (pair_euler_number h L K).trans hz
  rw [complexEulerClass_def] at he
  exact smooth_zero_free (n := 1) (real_dimension_of_complex (r := 1) h)
    (V := E) (E := W) (F := ℂ × ℂ) (by simp [finrank_prod]) _ _ he

end ComplexGeometry.SurfaceAnalysis
