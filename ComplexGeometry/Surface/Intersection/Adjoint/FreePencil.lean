module

import ComplexGeometry.Surface.Intersection.Adjoint.Isotropic
import ComplexGeometry.Surface.Intersection.Adjoint.MovingPart
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.IsotropicPencil

/-!
# Free pencils in the strict index case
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

include ha in
theorem IsNefOnCurves.exists_free_negative_pencil_or_excess (g : L.IsNefOnCurves d)
    (hz : L.intersectionNumber d L = 0)
    (hn : (canonicalLine E M).intersectionNumber d L < 0)
    (hl : 1 < finrank ℂ L.sections) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨t,s,hs,ht⟩ := exists_independent_sections_of_one_lt_finrank hl
  rcases g.exists_free_negative_factor_or_excess ha hz hn hs ht with
    ⟨A,p,q,_,_,_,hf,hq,hp,hh,_,_,hi⟩ | he
  · exact Or.inl ⟨A,p,q,hf,hq,hp,hh,hi⟩
  exact Or.inr he

include hm ha h hp hk hi in
/-- Algebraic dimension two supplies the index comparison for the moving
part. Minimality was used to obtain the isotropic adjoint system. -/
theorem IsNefOnCurves.exists_negative_pencil_of_strict_index_or_excess :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases h.exists_isotropic_adjoint_or_excess hm ha hp hk hi 1 0 with
    ⟨_,_,_,_,_,_,hn,hg,hz,hl⟩ | he
  · exact hg.exists_free_negative_pencil_or_excess ha hz hn hl
  exact Or.inr he

end ComplexGeometry.LineCocycle
