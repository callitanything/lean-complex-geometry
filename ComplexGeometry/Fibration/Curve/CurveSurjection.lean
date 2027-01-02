module

import ComplexGeometry.Fibration.Curve.CurveOpenMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Nonconstant proper maps to a smooth curve

These criteria supply the openness and surjectivity needed for descent.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace M] [T2Space B]

include hp

/-- Check nonconstancy by surjectivity. -/
theorem isOpenMap_of_surjective_to_curve [Nontrivial B] (hs : Surjective p) : IsOpenMap p := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne B
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact isOpenMap_of_nonconstant_to_curve hp ⟨x, y, hab⟩

/-- A nonconstant proper map from a connected source onto its connected target curve. -/
theorem surjective_of_proper_nonconstant_to_curve [PreconnectedSpace B]
    (hpr : IsProperMap p) (hn : ∃ x y, p x ≠ p y) : Surjective p := by
  have ho : IsOpen (range p) := (isOpenMap_of_nonconstant_to_curve hp hn).isOpen_range
  have hc : IsClosed (range p) := hpr.isClosedMap.isClosed_range
  have hne : (range p).Nonempty := by
    obtain ⟨x, _, _⟩ := hn
    exact ⟨p x, x, rfl⟩
  have he : range p = univ := (show IsClopen (range p) from ⟨hc, ho⟩).eq_univ hne
  exact range_eq_univ.mp he

end ComplexGeometry
