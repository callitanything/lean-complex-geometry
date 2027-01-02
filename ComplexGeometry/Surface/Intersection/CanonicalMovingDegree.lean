module

import ComplexGeometry.Surface.Intersection.OrthogonalTest
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.MovingDenominator
import ComplexGeometry.Surface.Elliptic.Classification.CanonicalTest
import ComplexGeometry.Surface.Intersection.EllipticPencil
import ComplexGeometry.Surface.Intersection.IsotropicPencil
import ComplexGeometry.Surface.Intersection.ZeroMovingSquare

/-!
# A moving system orthogonal to the canonical line in the residual case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {ι : Type*} {L : LineCocycle E M ι}
  (hr : 1 < finrank ℂ L.sections)

include ha h hk hr

/-- No sign assumption is made on the fixed part of the system. -/
theorem canonical_intersection_eq_zero_of_moving (hz : (canonicalLine E M).intersectionNumber d L = 0)
    {ν : Type*} (J : LineCocycle E M ν) :
    (canonicalLine E M).intersectionNumber d J = 0 := by
  obtain ⟨u,v,hv,hn⟩ := exists_independent_sections_of_one_lt_finrank hr
  obtain ⟨A,s,t,a,ht,hu,_,hd,_,hg⟩ := exists_pencil_factor d (L.dense_nonzero hv) u
  have hc := h.intersection_eq_zero_of_divides (L.dense_nonzero hv) (u := t) ⟨a,ht⟩ hz
  have ht' : t ≠ 0 := by
    intro he
    exact hv (ht.symm.trans (by rw [he,map_zero]))
  rcases (hg.intersection_nonneg hd).lt_or_eq with hp | he
  · exact h.intersection_zero_of_orthogonal ht' hp hc J
  have hi : ∀ c : ℂ, s ≠ c • t := by
    intro c hs
    apply hn c
    rw [← ht,← hu,hs]
    exact (a.mapSections.restrictScalars ℂ).map_smul c t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f,_⟩ :=
    exists_elliptic_factor_of_isotropic_pencil d h hc hg he.symm ht' hi
  exact (f.kodairaDimension_ne_bot_of_nef ha h hk).elim

theorem canonical_intersection_pos_of_moving {ν : Type*} {J : LineCocycle E M ν}
    (hj : (canonicalLine E M).intersectionNumber d J ≠ 0) :
    0 < (canonicalLine E M).intersectionNumber d L := by
  obtain ⟨_,v,hv,_⟩ := exists_independent_sections_of_one_lt_finrank hr
  rcases (h.intersection_nonneg (dense_nonzero hv)).lt_or_eq with hp | hz
  · exact hp
  exact (hj (canonical_intersection_eq_zero_of_moving ha h hk hr hz.symm J)).elim

end ComplexGeometry
