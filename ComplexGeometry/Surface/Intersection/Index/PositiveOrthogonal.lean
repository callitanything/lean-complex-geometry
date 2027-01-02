module

import ComplexGeometry.Surface.Intersection.Index.OrthogonalPencil
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# An orthogonal pair with positive squares gives a cohomology witness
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {κ : Type*} {B : LineCocycle E M κ}

omit [ConnectedSpace M] in
/-- In the span of two orthogonal positive lines there is a line
of positive square orthogonal to any prescribed line. -/
theorem exists_positive_orthogonal_of_pair
    (ha : 0 < A.intersectionNumber d A) (hl : 0 < L.intersectionNumber d L)
    (ho : A.intersectionNumber d L = 0) (B : LineCocycle E M κ) :
    ∃ J : LineCocycle E M (μ × ι), B.intersectionNumber d J = 0 ∧
      0 < J.intersectionNumber d J := by
  let a := B.intersectionNumber d A
  let l := B.intersectionNumber d L
  obtain ⟨p,q,he,hpq⟩ : ∃ p q : ℤ, p * a + q * l = 0 ∧ (p ≠ 0 ∨ q ≠ 0) := by
    by_cases hz : a = 0
    · exact ⟨1,0,by simp [hz],Or.inl one_ne_zero⟩
    exact ⟨-l,a,by ring,Or.inr hz⟩
  refine ⟨(A.power p).tensor (L.power q), ?_, ?_⟩
  · rw [intersectionNumber_tensor_right, intersectionNumber_power_right,
      intersectionNumber_power_right]
    exact he
  · have ho' := (intersectionNumber_comm d L A).trans ho
    simp only [intersectionNumber_tensor_left, intersectionNumber_power_left,
      intersectionNumber_tensor_right, intersectionNumber_power_right, ho, ho',
      mul_zero, zero_add, add_zero, ← mul_assoc, ← sq]
    rcases hpq with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem orthogonal_nonpos_or_excess (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (ho : A.intersectionNumber d L = 0) :
    L.intersectionNumber d L ≤ 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases le_or_gt (L.intersectionNumber d L) 0 with h | h
  · exact Or.inl h
  obtain ⟨H,s,t,hs,hf,_,hh,_⟩ := exists_positive_pencil d hx
  obtain ⟨J,hj,hp⟩ := exists_positive_orthogonal_of_pair ha h ho H
  have hn : s ≠ 0 := by
    obtain ⟨x,he⟩ := hs.nonempty
    intro hz
    exact he (by rw [hz]; rfl)
  exact Or.inr (exists_excess_of_orthogonal_pencil hx hn hf hh hj hp)

end ComplexGeometry.LineCocycle
