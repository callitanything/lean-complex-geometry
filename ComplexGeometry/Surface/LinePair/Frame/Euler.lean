module

public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.SmoothSection
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# The Euler number of a line bundle and its inverse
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle
omit [ConnectedSpace X] in
theorem pair_euler_number {κ : Type*} (K : LineCocycle E X κ) :
    ((complexFundamentalOrientation X (r := 1) h).evalFundamentalClass
      (real_dimension_of_complex (r := 1) h) integerCoefficients.{0} (ContinuousMap.id X)
      (complexEulerClass (ℂ × ℂ) (L.bundleCore.Fiber ×ᵇ K.bundleCore.Fiber)
        (r := 1) (by simp [finrank_prod]))).down =
      L.intersectionNumber h K := by
  rw [complexEulerClass_prod (r₁ := 0) (r₂ := 0) (finrank_self ℂ) (finrank_self ℂ)]
  rfl

omit [ConnectedSpace X] in
theorem pair_euler_zero {κ : Type*} (K : LineCocycle E X κ)
    (hk : K.eulerClass = -L.eulerClass) (hz : L.intersectionNumber h L = 0) :
    ((complexFundamentalOrientation X (r := 1) h).evalFundamentalClass
      (real_dimension_of_complex (r := 1) h) integerCoefficients.{0} (ContinuousMap.id X)
      (complexEulerClass (ℂ × ℂ) (L.bundleCore.Fiber ×ᵇ K.bundleCore.Fiber)
        (r := 1) (by simp [finrank_prod]))).down = 0 := by
  rw [pair_euler_number, LineCocycle.intersectionNumber, hk, map_neg]
  exact (congrArg Neg.neg hz).trans neg_zero

end ComplexGeometry.SurfaceAnalysis
