module

import ComplexGeometry.Topology.Map.Connected.DenseFibers
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
import ComplexGeometry.Curve.Chart.CurveParameter

/-!
# Passing from connected fibers off a discrete set to every fiber

Only the base needs charts in the complex line. Open proper maps
detect connectedness on any dense set.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]

theorem nhdsNE_neBot_curve (b : B) : (𝓝[≠] b).NeBot := by
  have hf : ∃ᶠ a in 𝓝 b, a ≠ b := by
    apply Filter.not_eventually.mp
    intro hh
    have hz : ∀ᶠ a in 𝓝 b, curveParameter b a = 0 := by
      filter_upwards [hh] with a ha
      have hab : a = b := ha
      simp [hab]
    have htop := curveOrderAt_eq_top.mpr hz
    rw [curveOrderAt_curveParameter] at htop
    simp at htop
  have hs : {a : B | a ≠ b} = ({b} : Set B)ᶜ := by ext a; simp
  have hn := Filter.frequently_iff_neBot.mp hf
  simpa only [nhdsWithin, hs] using hn

theorem dense_of_mem_codiscrete_curve {S : Set B} (h : S ∈ Filter.codiscrete B) :
    Dense S := by
  intro b
  apply mem_closure_iff_frequently.mpr
  let _ : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have he : ∀ᶠ z in 𝓝[≠] b, z ∈ S := mem_codiscrete_iff_forall_mem_nhdsNE.mp h b
  exact he.frequently.filter_mono nhdsWithin_le_nhds

theorem isConnected_fiber_of_codiscrete {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : X → B} (hpr : IsProperMap p) (ho : IsOpenMap p)
    (h : ∀ᶠ b in Filter.codiscrete B, IsConnected (p ⁻¹' {b})) (b : B) :
    IsConnected (p ⁻¹' {b}) := by
  have hd : Dense {a : B | IsConnected (p ⁻¹' {a})} := dense_of_mem_codiscrete_curve h
  have hpre : Dense {a : B | IsPreconnected (p ⁻¹' {a})} :=
    hd.mono (show {a : B | IsConnected (p ⁻¹' {a})} ⊆
      {a : B | IsPreconnected (p ⁻¹' {a})} from fun _ ha ↦ ha.isPreconnected)
  have hrange : Dense (range p) := hd.mono (by
    intro a (ha : IsConnected (p ⁻¹' {a}))
    obtain ⟨x, hx⟩ := ha.nonempty
    exact ⟨x, hx⟩)
  have hsur : b ∈ range p := hpr.isClosedMap.isClosed_range.closure_eq ▸ hrange b
  obtain ⟨x, hx⟩ := hsur
  exact ⟨⟨x, hx⟩, isPreconnected_fiber_of_dense hpr ho hpre b⟩

end ComplexGeometry
