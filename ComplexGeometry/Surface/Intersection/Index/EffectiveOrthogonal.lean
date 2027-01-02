module

public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Intersection.Index.PositiveOrthogonal
import ComplexGeometry.Surface.Intersection.Index.Radical
import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.Surface.Intersection.NonnegativeSystems
import ComplexGeometry.Surface.Intersection.OrthogonalDivisor

/-!
# Strict negativity for a nonempty effective orthogonal divisor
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

/-- The divisor need not be reduced, irreducible or a member of a pencil. -/
theorem orthogonal_negative_or_excess (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (ho : A.intersectionNumber d L = 0)
    {s : L.sections} (hs : s ≠ 0) {x : M} (hz : s.val x = 0) :
    L.intersectionNumber d L < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases orthogonal_nonpos_or_excess hx ha ho with h | he
  · rcases h.lt_or_eq with h | h
    · exact Or.inl h
    right
    obtain ⟨H,u,v,_,hf,_,hp,_⟩ := exists_positive_pencil d hx
    rcases orthogonal_radical_or_excess hx ha ho h H with hH | he
    · rcases orthogonal_radical_or_excess hx ha ho h (canonicalLine E M) with hK | he
      · obtain ⟨m,n,hm,hn⟩ := exists_second_cohomology_of_orthogonal_divisor hx
          (isNefOnCurves_of_pencil d hf) hp hs hz hH h hK
        exact exists_centered_second_excess (hn.trans_lt hm)
      exact he
    exact he
  exact Or.inr he

/-- A nonempty effective divisor of nonnegative square must meet
an effective divisor of positive square if their intersection is proper. -/
theorem intersection_pos_or_excess_of_proper (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (hl : 0 ≤ L.intersectionNumber d L)
    {t : A.sections} (ht : Dense {x | t.val x ≠ 0}) {s : L.sections} (hs : s ≠ 0)
    (hf : (commonZeros t s).Finite) {x : M} (hz : s.val x = 0) :
    0 < A.intersectionNumber d L ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases (intersectionNumber_nonneg d ht hf).lt_or_eq with h | ho
  · exact Or.inl h
  exact Or.inr ((orthogonal_negative_or_excess hx ha ho.symm hs hz).resolve_left hl.not_gt)

end ComplexGeometry.LineCocycle
