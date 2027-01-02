module

import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Testing numerical triviality against a positive effective class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}
variable {d : finrank ℂ E = 2} {μ : Type*} {A : LineCocycle E M μ}
  {u : A.sections}

theorem IsNefOnCurves.nonneg_of_orthogonal (h : L.IsNefOnCurves d)
    (hu : u ≠ 0) (hp : 0 < A.intersectionNumber d A) (hz : L.intersectionNumber d A = 0)
    (K : LineCocycle E M κ) : 0 ≤ L.intersectionNumber d K := by
  obtain ⟨m,v,hv⟩ := (eventually_nonzero_twist d K (A.dense_nonzero hu) hp).exists
  have hi := h.intersection_nonneg (dense_nonzero hv)
  rwa [intersectionNumber_tensor_right, intersectionNumber_power_right, hz, mul_zero, add_zero] at hi

/-- Twisting by a sufficiently high power of the positive line
tests both signs of any prescribed class. -/
theorem IsNefOnCurves.intersection_zero_of_orthogonal (h : L.IsNefOnCurves d)
    (hu : u ≠ 0) (hp : 0 < A.intersectionNumber d A) (hz : L.intersectionNumber d A = 0)
    (K : LineCocycle E M κ) : L.intersectionNumber d K = 0 := by
  have hi := h.nonneg_of_orthogonal hu hp hz (K.power (-1))
  rw [intersectionNumber_power_right, neg_one_mul, neg_nonneg] at hi
  exact le_antisymm hi (h.nonneg_of_orthogonal hu hp hz K)

theorem IsNefOnCurves.intersection_zero_of_negative_power (h : L.IsNefOnCurves d)
    (g : A.IsNefOnCurves d) (hu : u ≠ 0) (hp : 0 < A.intersectionNumber d A)
    {e : ℤ} (he : e < 0) {v : (L.power e).sections} (hv : v ≠ 0)
    (K : LineCocycle E M κ) : L.intersectionNumber d K = 0 := by
  apply h.intersection_zero_of_orthogonal hu hp _ K
  refine le_antisymm ?_ (h.intersection_nonneg (A.dense_nonzero hu))
  have hi := g.intersection_nonneg (dense_nonzero hv)
  rw [intersectionNumber_comm, intersectionNumber_power_left] at hi
  exact nonpos_of_mul_nonneg_right hi he

end ComplexGeometry.LineCocycle
