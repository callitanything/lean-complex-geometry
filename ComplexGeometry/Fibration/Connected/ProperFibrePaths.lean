module

public import ComplexGeometry.Fibration.RegularValue.RegularTrace
public import ComplexGeometry.Topology.Map.Connected.ProperTrace
public import ComplexGeometry.AnalyticSet.AnalyticLoci
public import ComplexGeometry.AnalyticSet.Complement.AnalyticSetPaths

/-!
# Connectedness and path connectedness over critical values

A proper holomorphic surjection between manifolds with connected
source and preconnected regular fibres has path connected fibres.
This includes fibres of larger dimension.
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

theorem isConnected_fibre_proper (b : B) : IsConnected (f ⁻¹' {b}) := by
  let : Nonempty B := ⟨b⟩
  exact isConnected_fibre_of_trace hp hs (hasConnectedTrace_regularValueLocus hf hp hs)
    (dense_regularTube hf hp hs) (fun y hy ↦ hc y ((mem_regularValueLocus hf hp y).mp hy)) b

theorem isPathConnected_fibre_proper (b : B) : IsPathConnected (f ⁻¹' {b}) := by
  let := isConnected_iff_connectedSpace.mp (isConnected_fibre_proper hf hp hs hc b)
  let := (isAnalyticSubset_fibre hf b).locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr PathConnectedSpace.of_locallyPathConnectedSpace

theorem isConnected_preimage_proper {U : Set B} (hU : IsConnected U) :
    IsConnected (f ⁻¹' U) :=
  isConnected_preimage_of_closedMap hp.isClosedMap hU (fun b _ ↦
    isConnected_fibre_proper hf hp hs hc b)

end ComplexGeometry
