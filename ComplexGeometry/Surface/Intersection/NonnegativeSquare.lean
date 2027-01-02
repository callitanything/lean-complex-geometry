module

import ComplexGeometry.Surface.Intersection.SectionTest
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Intersection.MemberEstimate
import ComplexGeometry.Surface.Intersection.NonnegativeSystems
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Self-intersection for a line of nonnegative degree on curves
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

private theorem test_square {p b : ℤ} (hp : 0 < p) (hb : 0 < b) (a : ℤ) :
    0 < 2 * b * (2 * b * p + (2 * a + 1) * a) +
      (2 * a + 1) * (2 * b * a + (2 * a + 1) * (-b)) := by
  have h : 0 < 4 * b * p + 4 * a ^ 2 - 1 := by
    nlinarith [show (1 : ℤ) ≤ b * p from mul_pos hb hp, sq_nonneg a]
  convert mul_pos hb h using 1
  ring

omit [ConnectedSpace M] in
/-- A negative square would produce a line of positive square and
positive test degree, with every positive power of negative degree
against the original line. -/
theorem IsNefOnCurves.exists_positive_test_of_neg (h : L.IsNefOnCurves d)
    {u : A.sections} (hu : Dense {x | u.val x ≠ 0}) (hp : 0 < A.intersectionNumber d A)
    (hl : L.intersectionNumber d L < 0) :
    ∃ B : LineCocycle E M (μ × ι), 0 < B.intersectionNumber d B ∧
      0 < A.intersectionNumber d B ∧ L.intersectionNumber d B < 0 := by
  let a := L.intersectionNumber d A
  let b := -(L.intersectionNumber d L)
  have ha : 0 ≤ a := h.intersection_nonneg hu
  have hb : 0 < b := neg_pos.mpr hl
  have he : L.intersectionNumber d L = -b := (neg_neg _).symm
  refine ⟨(A.power (2*b)).tensor (L.power (2*a+1)), ?_, ?_, ?_⟩
  · simp only [intersectionNumber_tensor_left, intersectionNumber_power_left,
      intersectionNumber_tensor_right, intersectionNumber_power_right, intersectionNumber_comm d A L,
      he]
    exact test_square hp hb a
  · rw [intersectionNumber_tensor_right, intersectionNumber_power_right, intersectionNumber_power_right,
      intersectionNumber_comm d A L]
    exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by omega : 0 ≤ 2*a+1) ha)
  · rw [intersectionNumber_tensor_right, intersectionNumber_power_right,
      intersectionNumber_power_right, he]
    change 2 * b * a + (2*a+1) * -b < 0
    linarith

theorem IsNefOnCurves.square_nonneg_or_excess (h : L.IsNefOnCurves d)
    (ha : algebraicDimension E M = 2) :
    0 ≤ L.intersectionNumber d L ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : 0 ≤ L.intersectionNumber d L
  · exact Or.inl he
  obtain ⟨A,u,w,hu,hf,_,hp,_⟩ := exists_positive_pencil d ha
  obtain ⟨B,hb,hd,hn⟩ := h.exists_positive_test_of_neg hu hp (lt_of_not_ge he)
  have g := isNefOnCurves_of_pencil d hf
  rcases g.positive_square_or_excess ha hb hd with hs | hE
  · obtain ⟨n,hp,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and hs).exists
    have hv := h.finrank_zero_of_neg (K := B.power n) (by
      rw [intersectionNumber_power_right]
      exact mul_neg_of_pos_of_neg (by positivity) hn)
    exact (hs.ne hv.symm).elim
  exact Or.inr hE

end ComplexGeometry.LineCocycle
