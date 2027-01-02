module

import ComplexGeometry.Curve.Map.FiniteCurveMap
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# A simultaneous finite map on the connected components of a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

theorem exists_finite_sphere_map (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] :
    ∃ f : B → RiemannSphere, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f ∧ ∀ y, (f ⁻¹' {y}).Finite := by
  let := ChartedSpace.locallyConnectedSpace ℂ B
  let c := (ConnectedComponents.mk : B → ConnectedComponents B)
  let U (j : ConnectedComponents B) : Opens B :=
    ⟨c ⁻¹' {j}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have conn (j : ConnectedComponents B) : ConnectedSpace (U j) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
    change ConnectedSpace ↥(c ⁻¹' {c x})
    rw [show c ⁻¹' {c x} = connectedComponent x from connectedComponents_preimage_singleton]
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have comp (j : ConnectedComponents B) : CompactSpace (U j) :=
    isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact
  choose F hF _ hf using fun j ↦ exists_finite_sphere_map_of_connected (U j)
  let f (x : B) : RiemannSphere := F (c x) ⟨x,rfl⟩
  have h (j : ConnectedComponents B) (x : U j) : f x = F j x := by
    rcases x with ⟨x,h⟩
    change c x = j at h
    subst j
    rfl
  refine ⟨f,fun x ↦ ?_,fun y ↦ ?_⟩
  · let z : U (c x) := ⟨x,rfl⟩
    apply (contMDiffAt_subtype_iff (x := z) (f := f)).mp
    rw [funext (h (c x))]
    exact hF _ z
  · apply (Set.finite_iUnion (fun j ↦ (hf j y).image Subtype.val)).subset
    intro x hx
    refine mem_iUnion.mpr ⟨c x,⟨x,rfl⟩,?_,rfl⟩
    exact hx

end ComplexGeometry
