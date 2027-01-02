module

import ComplexGeometry.Surface.Intersection.Index.Isotropic
import ComplexGeometry.Surface.Intersection.Index.EffectiveOrthogonal
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Intersection.NonnegativeSystems
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The sign on a nonempty orthogonal isotropic divisor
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  {s : L.sections} {u : H.sections} (ha : algebraicDimension E M = 2)
  (hz : L.intersectionNumber d L = 0) (hk : (canonicalLine E M).intersectionNumber d L < 0)

include ha hz hk in
/-- The two supports may share components. No sign condition on
the residual divisor is needed. -/
theorem canonical_neg_of_orthogonal_isotropic_or_excess (hs : s ≠ 0)
    (ho : L.intersectionNumber d H = 0) (hi : H.intersectionNumber d H = 0)
    (hu : u ≠ 0) {x : M} (hx : u.val x = 0) :
    (canonicalLine E M).intersectionNumber d H < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨A,p,q,_,hf,_,hp,_⟩ := exists_positive_pencil d ha
  have hn := isNefOnCurves_of_pencil d hf
  rcases (hn.intersection_nonneg (dense_nonzero hu)).lt_or_eq with hpos | he
  · rcases isotropic_proportional_or_excess ha hp hz hi ho (canonicalLine E M) with hc | he
    · rw [intersectionNumber_comm d L (canonicalLine E M),
        intersectionNumber_comm d H (canonicalLine E M)] at hc
      left
      by_contra! h
      exact (mul_neg_of_pos_of_neg hpos hk).not_ge
        (hc.symm ▸ mul_nonneg (hn.intersection_nonneg (dense_nonzero hs)) h)
    exact Or.inr he
  exact Or.inr ((orthogonal_negative_or_excess ha hp he.symm hu hx).resolve_left hi.ge.not_gt)

end ComplexGeometry.LineCocycle
