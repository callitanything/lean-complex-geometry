module

import ComplexGeometry.Manifold.Covering.Lift.LocalSheetsModels
public import ComplexGeometry.Algebra.LinearMap.FiberAverage
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Averaging a holomorphic function over the sheets of a finite cover
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y}
  (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p) (hc : IsCoveringMap p)
  {d : ℕ} (hd : 0 < d)
  (a : ∀ y, Fin d ≃ {x : X // p x = y})

include hp hc hd in
theorem contMDiffOn_fiberAverage {U : Opens Y} {g : X → ℂ}
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g (p ⁻¹' (U : Set Y))) :
    ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fiberAverage a g) (U : Set Y) := by
  intro y hy
  have hcard (z : Y) : Nat.card {x : X // p x = z} = d := by
    simpa using Nat.card_congr (a z).symm
  obtain ⟨σ, hσ, hnear⟩ := exists_local_sheets_models hp hc hd hcard y
  obtain ⟨q, hq⟩ := hnear.self_of_nhds
  have hbase (i : Fin d) : p (σ i y) = y := by
    rw [← hq i]
    exact (q i).property
  have hU : IsOpen (p ⁻¹' (U : Set Y)) := U.isOpen.preimage hp.contMDiff.continuous
  have hsum : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun z ↦ ∑ i, g (σ i z)) y := by
    apply ContMDiffAt.sum
    intro i _
    have hmem : σ i y ∈ p ⁻¹' (U : Set Y) := by
      change p (σ i y) ∈ U
      rw [hbase i]
      exact hy
    exact ((hg (σ i y) hmem).contMDiffAt (hU.mem_nhds hmem)).comp y (hσ i)
  apply (hsum.div_const (d : ℂ) : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun z ↦ (∑ i, g (σ i z)) / d) y).contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [nhdsWithin_le_nhds hnear] with z hz
  obtain ⟨e, he⟩ := hz
  rw [fiberAverage_eq a g z e]
  simp only [he]

end ComplexGeometry
