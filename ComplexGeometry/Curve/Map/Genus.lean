module

import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Genus under a surjection of compact curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

theorem plurigenus_one_eq_curveGenus :
    plurigenus ℂ B 1 = curveGenus B := by
  rw [plurigenus, Nat.cast_one, ← canonicalLine_sections, power_one, finrank_canonicalLine]

variable {B} {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [ConnectedSpace C]

theorem curveGenus_le_of_surjective {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r)
    (hs : Surjective r) : curveGenus B ≤ curveGenus C := by
  rw [← plurigenus_one_eq_curveGenus, ← plurigenus_one_eq_curveGenus]
  exact plurigenus_le_of_surjective hr hs 1

end ComplexGeometry
