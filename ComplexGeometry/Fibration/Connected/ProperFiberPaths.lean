module

import ComplexGeometry.Fibration.RegularValue.RegularTrace
import ComplexGeometry.Topology.Map.Connected.ProperTrace
import ComplexGeometry.AnalyticSet.AnalyticLoci
import ComplexGeometry.AnalyticSet.Complement.AnalyticSetPaths
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Connectedness and path connectedness over critical values

A proper holomorphic surjection between manifolds with connected
source and preconnected regular fibers has path connected fibers.
This includes fibers of larger dimension.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] [T2Space B]
  {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f)

variable [PreconnectedSpace X] (hs : Surjective f)
  (hc : ∀ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) →
    IsPreconnected (f ⁻¹' {b}))

include hf hp hs hc

theorem isConnected_fiber_proper (b : B) : IsConnected (f ⁻¹' {b}) := by
  let : Nonempty B := ⟨b⟩
  exact isConnected_fiber_of_trace hp hs (hasConnectedTrace_regularValueLocus hf hp hs)
    (dense_regularTube hf hp hs) (fun y hy ↦ hc y ((mem_regularValueLocus hf hp y).mp hy)) b

theorem isPathConnected_fiber_proper (b : B) : IsPathConnected (f ⁻¹' {b}) := by
  let := isConnected_iff_connectedSpace.mp (isConnected_fiber_proper hf hp hs hc b)
  let := (isAnalyticSubset_fiber hf b).locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr PathConnectedSpace.of_locallyPathConnectedSpace

theorem isConnected_preimage_proper {U : Set B} (hU : IsConnected U) :
    IsConnected (f ⁻¹' U) :=
  isConnected_preimage_of_closedMap hp.isClosedMap hU (fun b _ ↦
    isConnected_fiber_proper hf hp hs hc b)

end ComplexGeometry
