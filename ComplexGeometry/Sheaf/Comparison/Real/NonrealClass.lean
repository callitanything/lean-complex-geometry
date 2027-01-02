module

import ComplexGeometry.Sheaf.Comparison.Real.PeriodDimension
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# Nonreal holomorphic cocycles in degree one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [PreconnectedSpace X]

theorem exists_nonreal_holomorphicCechClass
    (h : firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) :
    ∃ (U : X → Opens X) (_ : ∀ i, i ∈ U i) (hu : iSup U = ⊤)
      (w : A (holomorphicAdditiveSheaf E X) U 1) (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0),
      holomorphicCechClass hu hw ∉ realPeriodImage E X 1 := by
  have hq : 0 < finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) := by
    rw [← firstBettiNumber_add_realPeriodCodimension E X] at h
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,Nat.cast_zero,add_zero] at h
    exact (lt_irrefl _ h)
  let := nontrivial_of_finrank_pos hq
  obtain ⟨y,hy⟩ := exists_ne (0 : holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1)
  obtain ⟨x,rfl⟩ := (realPeriodImage E X 1).mkQ_surjective y
  obtain ⟨U,hU,hu,w,hw,he⟩ := exists_centered_cech_one (holomorphicAdditiveSheaf E X) x
  refine ⟨U,hU,hu,w,hw,?_⟩
  change holomorphicCechClass hu hw = x at he
  rw [he]
  exact fun hx ↦ hy (Submodule.Quotient.mk_eq_zero _ |>.mpr hx)

theorem exists_nonreal_holomorphicCechClass_of_three
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (U : X → Opens X) (_ : ∀ i, i ∈ U i) (hu : iSup U = ⊤)
      (w : A (holomorphicAdditiveSheaf E X) U 1) (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0),
      holomorphicCechClass hu hw ∉ realPeriodImage E X 1 :=
  exists_nonreal_holomorphicCechClass (by rw [hb,hq]; norm_num)

end ComplexGeometry
