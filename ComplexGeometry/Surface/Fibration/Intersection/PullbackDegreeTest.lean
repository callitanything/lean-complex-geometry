module

import ComplexGeometry.Surface.Intersection.PositiveTest
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.LineBundle.Projection.ProjectionDimension
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil

/-!
# The curve test for a line from the base and the sign of its degree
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
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι : Type*} {L : LineCocycle ℂ B ι}
  {d : finrank ℂ E = 2}

include hs

omit [ConnectedSpace M] in
theorem unbounded_sections_pullback_of_pos (hl : 0 < L.degree) (C : ℕ) :
    ∃ n : ℕ, C < finrank ℂ ((L.pullback hp).power n).sections := by
  let n := C + curveGenus B
  refine ⟨n, ?_⟩
  rw [← pullback_power]
  apply lt_of_lt_of_le _ ((L.power n).finrank_le_pullback hp hs)
  apply lt_of_lt_of_le _ ((L.power n).finrank_bounds.1)
  rw [degree_power]
  have := le_mul_of_one_le_right (Int.natCast_nonneg n) hl
  dsimp only [n] at *
  omega

/-- A positive pencil on the total surface detects a negative
base degree using the growing systems of the inverse line. -/
theorem degree_nonneg_of_nef_pullback (ha : algebraicDimension E M = 2)
    (h : (L.pullback hp).IsNefOnCurves d) : 0 ≤ L.degree := by
  by_contra! hn
  obtain ⟨A,t,v,ht,hf,_,hA,_⟩ := exists_positive_pencil d ha
  have hne : t ≠ 0 := by
    obtain ⟨x,hx⟩ := ht.nonempty
    intro e
    exact hx (by rw [e]; rfl)
  have hd : 0 < (L.power (-1)).degree := by rwa [degree_power, neg_one_mul, neg_pos]
  have hi := intersection_pos_of_unbounded_sections d hne hf hA
    (unbounded_sections_pullback_of_pos hp hs hd)
  rw [pullback_power, intersectionNumber_comm, intersectionNumber_power_left, neg_one_mul] at hi
  exact (h.intersection_nonneg ht).not_gt (neg_pos.mp hi)

end ComplexGeometry.LineCocycle
