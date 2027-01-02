module

import ComplexGeometry.Surface.AlgebraicDimension.MovingDenominator
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Comparing self-intersections before and after removing a fixed divisor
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

/-- Compare intersections without any assumption on components shared by
the divisor, its residual divisor, and the testing line. -/
theorem IsNefOnCurves.intersection_le_of_divides (h : L.IsNefOnCurves d)
    {ν : Type*} {A : LineCocycle E M ν} {u : A.sections}
    (ht : Dense {x | t.val x ≠ 0}) (he : DividesSection u t) :
    L.intersectionNumber d A ≤ L.intersectionNumber d K := by
  obtain ⟨b, hb⟩ := he
  have hi := h.intersection_nonneg (K := A.homLine K) (t := b) (dense_nonzero_factors hb ht).2
  rwa [intersectionNumber_homLine_right, sub_nonneg] at hi

theorem IsNefOnCurves.square_le_of_divides (h : L.IsNefOnCurves d)
    (g : K.IsNefOnCurves d) (ht : Dense {x | t.val x ≠ 0}) (he : DividesSection s t) :
    L.intersectionNumber d L ≤ K.intersectionNumber d K := by
  apply (h.intersection_le_of_divides ht he).trans
  rw [intersectionNumber_comm]
  exact g.intersection_le_of_divides ht he

/-- Two independent ratios in one system imply a strictly positive square
when the original line has nonnegative degree on all curves. -/
theorem IsNefOnCurves.positive_square_of_independent_ratios (h : L.IsNefOnCurves d)
    (hs : Dense {x | s.val x ≠ 0}) (u : Fin 2 → L.sections)
    (hi : AlgebraicIndependent ℂ (fun i ↦ meromorphicQuotient (u i) s hs)) :
    0 < L.intersectionNumber d L := by
  obtain ⟨A, w, _, hd, ha, hp⟩ := exists_positive_moving_divisor d hs u hi
  have hh := hp.trans_le (ha.square_le_of_divides (h.power 2) (dense_powSection hs 2) hd)
  rw [intersectionNumber_power_left, intersectionNumber_power_right] at hh
  norm_num at hh
  omega

end ComplexGeometry.LineCocycle
