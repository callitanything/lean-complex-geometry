module

public import ComplexGeometry.Topology.Map.Connected.DenseFibers
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Projected paths over a simply connected open

The source only needs to be locally path connected. The path obtained
upstairs has prescribed endpoints. Its projection is compared with the
original path using a homotopy relative to these endpoints.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

/-- Paths staying in the same simply connected set are homotopic relative to their endpoints. -/
theorem homotopic_of_range_subset {S : Set B} (hS : IsSimplyConnected S)
    {a b : B} {γ δ : Path a b} (hγ : range γ ⊆ S) (hδ : range δ ⊆ S) :
    γ.Homotopic δ := by
  let : SimplyConnectedSpace S := hS
  have hx : a ∈ S := hγ ⟨0, γ.source⟩
  have hy : b ∈ S := hγ ⟨1, γ.target⟩
  let p' : Path (⟨a, hx⟩ : S) ⟨b, hy⟩ :=
    { toFun := fun t ↦ ⟨γ t, hγ ⟨t, rfl⟩⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact γ.source
      target' := by apply Subtype.ext; exact γ.target }
  let q' : Path (⟨a, hx⟩ : S) ⟨b, hy⟩ :=
    { toFun := fun t ↦ ⟨δ t, hδ ⟨t, rfl⟩⟩
      continuous_toFun := δ.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact δ.source
      target' := by apply Subtype.ext; exact δ.target }
  have h := (SimplyConnectedSpace.paths_homotopic p' q').map
    ⟨Subtype.val, continuous_subtypeVal⟩
  have hp' : p'.map continuous_subtypeVal = γ := by ext t; rfl
  have hq' : q'.map continuous_subtypeVal = δ := by ext t; rfl
  rwa [hp', hq'] at h

/-- Local existence of a lift up to homotopy with any specified lifts of the endpoints. -/
theorem exists_projected_path_in_of_connected_preimage [LocallyPathConnectedSpace X]
    (hp : Continuous p)
    {U : Set B} (hu : IsOpen U) (hc : IsSimplyConnected U)
    (hpre : IsConnected (p ⁻¹' U))
    {x y : X} (γ : Path (p x) (p y)) (hγ : range γ ⊆ U) :
    ∃ δ : Path x y, range δ ⊆ p ⁻¹' U ∧ (δ.map hp).Homotopic γ := by
  have hpath := (hu.preimage hp).isConnected_iff_isPathConnected.mp hpre
  have hx : x ∈ p ⁻¹' U := hγ ⟨0, γ.source⟩
  have hy : y ∈ p ⁻¹' U := hγ ⟨1, γ.target⟩
  let j := hpath.joinedIn x hx y hy
  refine ⟨j.somePath, ?_, ?_⟩
  · rintro z ⟨t, rfl⟩
    exact j.somePath_mem t
  · apply homotopic_of_range_subset hc _ hγ
    rintro z ⟨t, rfl⟩
    exact j.somePath_mem t

/-- A dense set of preconnected fibers suffices for an open surjection. -/
theorem exists_projected_path_in [LocallyPathConnectedSpace X] (hp : Continuous p)
    (ho : IsOpenMap p) (hs : Surjective p)
    (hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})})
    {U : Set B} (hu : IsOpen U) (hc : IsSimplyConnected U)
    {x y : X} (γ : Path (p x) (p y)) (hγ : range γ ⊆ U) :
    ∃ δ : Path x y, range δ ⊆ p ⁻¹' U ∧ (δ.map hp).Homotopic γ :=
  exists_projected_path_in_of_connected_preimage hp hu hc
    (isConnected_preimage_of_dense_fibers hp ho hs hd hu hc.isPathConnected.isConnected) γ hγ

end ComplexGeometry
