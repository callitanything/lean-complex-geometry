module

public import ComplexGeometry.Topology.EulerClass.EulerKernel
public import ComplexGeometry.LineBundle.Euler.LineEulerClass

/-!
# Integral kernel of pullback to the nonzero vectors of a line cocycle
-/

public section

open CategoryTheory Bundle TauCeti Module

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M] (L : LineCocycle E M ι)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

theorem puncturedBundle_pullback_eq_zero_iff
    (a : (TopCat.of M).singularCohomology Singular.integerCoefficients.{0} ℤ
      Singular.integerCoefficients.{0} 2) :
    TopCat.singularCohomologyMap (TopCat.ofHom
      (zeroSectionComplProj ℂ L.bundleCore.Fiber)) 2 a = 0 ↔
      ∃ c : ℤ, c • L.eulerClass = a := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  let := VectorBundle.restrictScalars ℝ ℂ ℂ L.bundleCore.Fiber
  have hp : zeroSectionComplProjHom ℂ L.bundleCore.Fiber =
      TopCat.ofHom (zeroSectionComplProj ℂ L.bundleCore.Fiber) :=
    TopCat.ext fun v ↦ zeroSectionComplProjHom_apply _ _ v
  rw [← hp, eulerClass, complexEulerClass_def]
  exact ComplexGeometry.puncturedBundle_pullback_eq_zero_iff _ _ a

end ComplexGeometry.LineCocycle
