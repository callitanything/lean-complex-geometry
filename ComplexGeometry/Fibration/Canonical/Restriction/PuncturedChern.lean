module

import ComplexGeometry.LineBundle.Chern.Section
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Topology.FiberBundle.LocallyCompact
public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Chern.Basic

/-!
# The exponential first Chern class on the punctured bundle
-/

public section

open CategoryTheory Bundle TauCeti ANNS.AlgebraicTopology TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

theorem paracompactSpace_puncturedBundle [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] :
    ParacompactSpace (zeroSectionCompl ℂ L.bundleCore.Fiber) := by
  let := VectorBundle.restrictScalars ℝ ℂ ℂ L.bundleCore.Fiber
  have := (isOpen_zeroSectionCompl ℂ L.bundleCore.Fiber).locallyCompactSpace
  infer_instance

theorem puncturedBundle_firstChern [T2Space M] [ParacompactSpace M]
    [LocallyCompactSpace M] [SecondCountableTopology M] :
    singularPullback ℤ (zeroSectionComplProj ℂ L.bundleCore.Fiber) 2 L.firstChern = 0 := by
  have := L.paracompactSpace_puncturedBundle
  apply L.pullback_firstChern_eq_zero_of_lift _ (fun y ↦ y.val.snd)
  · exact continuous_subtypeVal
  · exact fun y ↦ mem_zeroSectionCompl.mp y.property

end ComplexGeometry.LineCocycle
