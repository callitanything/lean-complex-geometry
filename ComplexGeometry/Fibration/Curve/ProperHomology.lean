module

import ComplexGeometry.Fibration.Connected.ProperFiberPaths
import ComplexGeometry.Topology.Covering.Components.ProjectedLoops
import ComplexGeometry.Manifold.Topology.SimplyConnectedOpen
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# First homology of the base of a proper holomorphic surjection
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

variable (hs : Surjective f)
  (hc : ∀ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) →
    IsPreconnected (f ⁻¹' {b}))

include hp hs hc

theorem surjective_fundamentalGroup_map_proper [PreconnectedSpace X] (x : X) :
    Surjective (FundamentalGroup.map (⟨f,hf.continuous⟩ : C(X,B)) x) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  exact surjective_fundamentalGroup_map_of_connected_preimages hf.continuous hs
    (fun _ hU ↦ isConnected_preimage_proper hf hp hs hc hU)
    (exists_simplyConnected_open_of_real_model F) x

theorem surjective_firstHomology_map_proper [ConnectedSpace X] :
    Surjective (FirstHomology.map (⟨f,hf.continuous⟩ : C(X,B))) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace B := hs.pathConnectedSpace hf.continuous
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact surjective_firstHomology_map_of_fundamentalGroup
    (surjective_fundamentalGroup_map_proper hf hp hs hc x)

include hf in
theorem firstBettiNumber_le_proper [ConnectedSpace X] :
    firstBettiNumber B ≤ firstBettiNumber X :=
  firstBettiNumber_le_of_surjective_firstHomology (surjective_firstHomology_map_proper hf hp hs hc)

end ComplexGeometry
