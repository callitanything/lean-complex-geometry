module

import ComplexGeometry.Surface.Intersection.Adjoint.Effective
import ComplexGeometry.Surface.Intersection.Adjoint.Sections
import ComplexGeometry.Surface.Intersection.Adjoint.Pair
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Effective isotropic adjoint systems with negative canonical degree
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
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

include hm ha h hp hk hi

/-- The strict determinant inequality concerns the two selected lines.
One can require arbitrarily many sections and a large first coefficient
simultaneously. The other alternative exhibits the duality obstruction. -/
theorem IsNefOnCurves.exists_isotropic_adjoint_or_excess (t : ℕ) (N : ℝ) :
    (∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
        let D := (H.power n).tensor ((canonicalLine E M).power m)
        0 < H.intersectionNumber d D ∧ (canonicalLine E M).intersectionNumber d D < 0 ∧
          D.IsNefOnCurves d ∧ D.intersectionNumber d D = 0 ∧ t < finrank ℂ D.sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨n,m,hn,hm',hN,h₁,h₂,h₃,h₄⟩ := exists_adjoint_nonpos_square hp hk hi
    (2 * ((t : ℤ) + finrank ℂ (holomorphicCohomology E M 1))) N
  let D := (H.power n).tensor ((canonicalLine E M).power m)
  rcases h.many_sections_or_excess ha hk h₁.le t h₄ with he | he
  · have := nontrivial_of_finrank_pos ((Nat.zero_le t).trans_lt he)
    obtain ⟨s,hs⟩ := exists_ne (0 : D.sections)
    have hd := D.dense_nonzero hs
    have hnef := h.adjoint_of_effective hm hn.le hm'.le hd
    exact Or.inl ⟨n,m,hn,hm',hN,h₁,h₂,hnef,h₃.antisymm (hnef.intersection_nonneg hd),he⟩
  exact Or.inr he

end ComplexGeometry.LineCocycle
