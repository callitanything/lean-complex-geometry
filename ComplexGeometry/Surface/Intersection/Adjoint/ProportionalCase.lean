module

import ComplexGeometry.Surface.Intersection.Adjoint.IsotropicPower
import ComplexGeometry.Surface.Intersection.Index.Proportionality
import ComplexGeometry.Surface.Intersection.NonnegativeSquare
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Intersection.Adjoint.FreePencil
import ComplexGeometry.Surface.Intersection.Index.Determinant

/-!
# The numerical alternative to a free negative pencil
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
  (hk : (canonicalLine E M).intersectionNumber d H < 0)

include hm ha h hk

/-- The proportionality alternative concerns only the input line and
the canonical line. -/
theorem IsNefOnCurves.negative_pencil_or_proportional_or_excess :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr (Or.inr he)
  have hs := (h.square_nonneg_or_excess ha).resolve_right he
  rcases hs.lt_or_eq with hp | hz
  · have hi := (index_inequality_or_excess ha hp (canonicalLine E M)).resolve_right he
    have ht := (index_eq_iff_or_excess ha hp (canonicalLine E M)).resolve_right he
    rw [intersectionNumber_comm d H (canonicalLine E M)] at hi ht
    rcases hi.lt_or_eq with hl | hv
    · exact Or.inl ((h.exists_negative_pencil_of_strict_index_or_excess hm ha hp hk hl).resolve_right he)
    exact Or.inr (Or.inl ⟨hp,ht.mp hv⟩)
  exact Or.inl ((h.exists_negative_pencil_of_isotropic_or_excess ha hz.symm hk).resolve_right he)

end ComplexGeometry.LineCocycle
