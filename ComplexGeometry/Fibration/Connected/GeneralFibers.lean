module

import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Fibration.Curve.CurveSurjection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Recovering all connected fibers from the complement of a discrete set

For maps to a nonempty smooth curve, properness and connectedness of
the general fibers also give surjectivity. A preconnected complex
manifold as source then gives openness.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]

theorem infinite_curve (B : Type*) [TopologicalSpace B] [ChartedSpace ℂ B]
    [Nonempty B] [T1Space B] : Infinite B := by
  by_contra hn
  let _ : Finite B := not_infinite_iff_finite.mp hn
  have hu : (Set.univ : Set B).Finite := Set.finite_univ
  have he : (Set.univ : Set B)ᶜ ∈ Filter.codiscrete B :=
    compl_mem_codiscrete_iff.mpr ⟨hu.isClosed, hu.isDiscrete⟩
  have hd := dense_of_mem_codiscrete_curve he
  have hne := hd.nonempty
  simp at hne

theorem surjective_of_codiscrete_fibers {X : Type*} {p : X → B} [TopologicalSpace X]
    (hc : IsClosedMap p) (h : ∀ᶠ b in Filter.codiscrete B, (p ⁻¹' {b}).Nonempty) :
    Surjective p := by
  have hd : Dense (range p) := (dense_of_mem_codiscrete_curve h).mono (by
    intro b hb
    obtain ⟨x, hx⟩ := hb
    exact ⟨x, hx⟩)
  intro b
  change b ∈ range p
  exact hc.isClosed_range.closure_eq ▸ hd b

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space M] [PreconnectedSpace M] [T2Space B] [Nonempty B]

theorem isOpenMap_and_connected_fibers {p : M → B}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (h : ∀ᶠ b in Filter.codiscrete B, IsConnected (p ⁻¹' {b})) :
    IsOpenMap p ∧ Surjective p ∧ ∀ b, IsConnected (p ⁻¹' {b}) := by
  let _ : Infinite B := infinite_curve B
  have hs : Surjective p := surjective_of_codiscrete_fibers hpr.isClosedMap
    (h.mono (fun b hb ↦ hb.nonempty))
  have ho : IsOpenMap p := isOpenMap_of_surjective_to_curve hp hs
  exact ⟨ho, hs, isConnected_fiber_of_codiscrete hpr ho h⟩

end ComplexGeometry
