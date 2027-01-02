module

import ComplexGeometry.Surface.Intersection.NonnegativeSystems
import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Curve tests for effective adjoint classes on a minimal surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

theorem IsReducedSection.isNefOnCurves_of_canonical_neg (hm : IsMinimalSurface E M)
    {s : L.sections} {S : Set M} (hr : L.IsReducedSection s S)
    (hi : IsIrreducibleAnalyticSubset E S)
    (hk : (canonicalLine E M).intersectionNumber d L < 0) : L.IsNefOnCurves d := by
  rw [hr.isNefOnCurves_iff hi]
  by_contra! hs
  obtain ⟨i,hi,_⟩ := hr.exists_exceptional_of_neg d hi hs hk
  exact hm.no_exceptional i hi

/-- Any curve on which the combination could be negative has negative
canonical degree, so it itself meets every effective divisor nonnegatively. -/
theorem IsNefOnCurves.adjoint_of_effective (h : H.IsNefOnCurves d)
    (hm : IsMinimalSurface E M) {n m : ℤ} (hn : 0 ≤ n) (hp : 0 ≤ m)
    {s : ((H.power n).tensor ((canonicalLine E M).power m)).sections} (hs : Dense {x | s.val x ≠ 0}) :
    ((H.power n).tensor ((canonicalLine E M).power m)).IsNefOnCurves d := by
  intro S C hc
  rcases lt_or_ge ((canonicalLine E M).intersectionNumber d C.reducedLine) 0 with hk | hk
  · rw [intersectionNumber_comm]
    exact (C.isReduced_reducedSection.isNefOnCurves_of_canonical_neg hm hc hk).intersection_nonneg hs
  rw [intersectionNumber_tensor_left, intersectionNumber_power_left, intersectionNumber_power_left]
  exact add_nonneg (mul_nonneg hn (h C hc)) (mul_nonneg hp hk)

end ComplexGeometry.LineCocycle
