module

import ComplexGeometry.Topology.Period.Path.PathInduction
import ComplexGeometry.Topology.Covering.Components.ProjectedPath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
import ComplexGeometry.Topology.Map.Connected.DenseFibers

/-!
# Surjectivity on fundamental groups by connected preimages

It suffices that preimages of connected open sets are connected.
This holds for a closed map with connected fibers, and also for
an open surjection with preconnected fibers over a dense subset.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

section ConnectedPreimages

variable [LocallyPathConnectedSpace X] (hp : Continuous p)
    (hs : Surjective p)
    (ht : ∀ {U : Set B}, IsOpen U → IsConnected U → IsConnected (p ⁻¹' U))
    (hb : ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsSimplyConnected U)

include hp hs ht hb

/-- Lift after allowing a homotopy of the original path relative to its endpoints. -/
theorem exists_projected_path_of_connected_preimages {x y : X} (γ : Path (p x) (p y)) :
    ∃ δ : Path x y, (δ.map hp).Homotopic γ := by
  let R (a b : B) (γ : Path a b) : Prop :=
    ∀ (x y : X) (hx : p x = a) (hy : p y = b),
      ∃ δ : Path x y, (δ.map hp).Homotopic (γ.cast hx hy)
  have hlocal : ∀ a : B, ∃ U ∈ 𝓝 a, ∀ (b c : B) (γ : Path b c), range γ ⊆ U → R b c γ := by
    intro a
    obtain ⟨U, ha, hu, hc⟩ := hb a
    refine ⟨U, hu.mem_nhds ha, ?_⟩
    intro b c γ hγ x y hx hy
    subst b
    subst c
    obtain ⟨δ, _, hδ⟩ :=
      exists_projected_path_in_of_connected_preimage hp hu hc (ht hu hc.isPathConnected.isConnected) γ hγ
    exact ⟨δ, hδ⟩
  have htrans : ∀ {a b c : B} (γ : Path a b) (δ : Path b c),
      R a b γ → R b c δ → R a c (γ.trans δ) := by
    intro a b c γ δ hγ hδ x z hx hz
    obtain ⟨y, hy⟩ := hs b
    obtain ⟨u, hu⟩ := hγ x y hx hy
    obtain ⟨v, hv⟩ := hδ y z hy hz
    refine ⟨u.trans v, ?_⟩
    rw [Path.map_trans]
    have h := hu.hcomp hv
    have he : (γ.cast hx hy).trans (δ.cast hy hz) = (γ.trans δ).cast hx hz := by
      ext t
      rfl
    rw [he] at h
    exact h
  have hhom : ∀ {a b : B} {γ δ : Path a b}, γ.Homotopic δ → R a b γ → R a b δ := by
    intro a b γ δ hh h x y hx hy
    obtain ⟨u, hu⟩ := h x y hx hy
    exact ⟨u, hu.trans (hh.pathCast hx hy)⟩
  have h := path_induction_of_local R hlocal htrans hhom γ
  simpa using h x y rfl rfl

/-- Loops may be lifted up to homotopy at any chosen point of the source. -/
theorem surjective_fundamentalGroup_map_of_connected_preimages (x : X) :
    Surjective (FundamentalGroup.map (⟨p, hp⟩ : C(X, B)) x) := by
  intro q
  obtain ⟨γ, hγ⟩ := Quotient.mk_surjective q.toPath
  obtain ⟨δ, hδ⟩ := exists_projected_path_of_connected_preimages hp hs ht hb γ
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q :=
    congrArg FundamentalGroup.fromPath hγ
  calc
    _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.map hp)) := rfl
    _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hδ)
    _ = q := he

end ConnectedPreimages

variable [LocallyPathConnectedSpace X] (hp : Continuous p)
    (ho : IsOpenMap p) (hs : Surjective p)
    (hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})})
    (hb : ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsSimplyConnected U)

include hp ho hs hd hb

theorem exists_projected_path {x y : X} (γ : Path (p x) (p y)) :
    ∃ δ : Path x y, (δ.map hp).Homotopic γ :=
  exists_projected_path_of_connected_preimages hp hs
    (fun hu hc ↦ isConnected_preimage_of_dense_fibers hp ho hs hd hu hc) hb γ

theorem surjective_fundamentalGroup_map_of_dense_fibers (x : X) :
    Surjective (FundamentalGroup.map (⟨p, hp⟩ : C(X, B)) x) :=
  surjective_fundamentalGroup_map_of_connected_preimages hp hs
    (fun hu hc ↦ isConnected_preimage_of_dense_fibers hp ho hs hd hu hc) hb x

end ComplexGeometry
