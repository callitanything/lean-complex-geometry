module

import ComplexGeometry.Surface.Intersection.MovingSquare
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Multiplicity.MaximalVanishing
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Divisors of a pencil of square zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
  {S : Set M} {d : finrank ℂ E = 2}

/-- The test line can have common components with the two divisors. -/
theorem IsNefOnCurves.intersection_eq_zero_of_divides (h : L.IsNefOnCurves d)
    {ν : Type*} {A : LineCocycle E M ν} {u : A.sections}
    (ht : Dense {x | t.val x ≠ 0}) (he : DividesSection u t)
    (hz : L.intersectionNumber d K = 0) : L.intersectionNumber d A = 0 :=
  le_antisymm ((h.intersection_le_of_divides ht he).trans hz.le)
    (h.intersection_nonneg (dense_of_dividesSection he ht))

/-- If the original and moving lines both pass the curve test and the
original square is zero, all pairings of the moving line and residual line vanish. -/
theorem IsNefOnCurves.fixed_part_intersections (h : L.IsNefOnCurves d)
    (g : K.IsNefOnCurves d) (ht : Dense {x | t.val x ≠ 0})
    (he : DividesSection s t) (hz : K.intersectionNumber d K = 0) :
    L.intersectionNumber d L = 0 ∧ L.intersectionNumber d (L.homLine K) = 0 ∧
      (L.homLine K).intersectionNumber d (L.homLine K) = 0 := by
  have hkl := g.intersection_eq_zero_of_divides ht he hz
  have hlk : L.intersectionNumber d K = 0 := (intersectionNumber_comm d L K).trans hkl
  have hll := h.intersection_eq_zero_of_divides ht he hlk
  simp only [intersectionNumber_homLine_right, intersectionNumber_homLine_left, hll,
    hlk, hkl, hz, sub_zero, and_self]

end ComplexGeometry.LineCocycle
