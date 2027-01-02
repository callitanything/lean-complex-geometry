module

import ComplexGeometry.Algebra.IntersectionMatrix.IntegralBoundary
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Adjoint classes beyond or on the isotropic ray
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
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

include hp hk hi

/-- No effectivity or minimality is required for the numerical step. -/
theorem exists_adjoint_nonpos_square (T : ℤ) (N : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
      let D := (H.power n).tensor ((canonicalLine E M).power m)
      0 < H.intersectionNumber d D ∧ (canonicalLine E M).intersectionNumber d D < 0 ∧
        D.intersectionNumber d D ≤ 0 ∧
        T < D.intersectionNumber d D - (canonicalLine E M).intersectionNumber d D := by
  obtain ⟨n,m,hn,hm,hN,h₁,h₂,h₃,h₄⟩ := BinaryIntersection.exists_pair_of_strict_index hp hk hi T N
  refine ⟨n,m,hn,hm,hN,?_⟩
  dsimp only
  simp only [intersectionNumber_tensor_left, intersectionNumber_power_left,
    intersectionNumber_tensor_right, intersectionNumber_power_right,
    intersectionNumber_comm d H (canonicalLine E M)]
  unfold canonicalSquare at h₂ h₃ h₄
  exact ⟨by linarith only [h₁],by linarith only [h₂],
    by linarith only [h₃],by linarith only [h₄]⟩

end ComplexGeometry.LineCocycle
