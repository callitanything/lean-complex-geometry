module

import ComplexGeometry.LineBundle.Log.IntegralLogarithm
import ComplexGeometry.LineBundle.Log.PeriodLogAtlas
public import ComplexGeometry.LineBundle.Picard.Exponential
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# The kernel of the holomorphic exponential
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace PicardGroup

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [T2Space M] [ParacompactSpace M]

theorem exponentialClass_integral (a : SingularCohomology M ℤ 1) :
    exponentialClass (singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1 a) = 1 := by
  let q := (SingularEdge.sheaf (X := TopCat.of M) (locallyContractible_of_real_model E M) ℤ 1).symm a
  obtain ⟨U, hU, hu, z, hz, hq⟩ := exists_centered_cech_one (GX (TopCat.of M) ℤ) q
  obtain ⟨w, hw⟩ := LineCocycle.exists_logAtlas_trivial_integral E hU hu z hz
  have he : w.holomorphicClass = singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1 a := by
    rw [hw, hq]
    rfl
  rw [← he, exponentialClass_holomorphicClass, LineCocycle.picardClass_trivial]

/-- Exactness is over the integers with the same normalization as the
first Chern class. -/
theorem exponentialClass_eq_one_iff (x : holomorphicCohomology E M 1) :
    exponentialClass x = 1 ↔
      x ∈ (singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1).range := by
  constructor
  · intro hx
    obtain ⟨L, u, hu⟩ := LineCocycle.exists_logAtlas_holomorphicClass x
    have ht : L.IsTrivial := by
      apply (LineCocycle.picardClass_eq_one_iff L).mp
      rw [← exponentialClass_holomorphicClass u, hu]
      exact hx
    rw [← hu]
    exact u.holomorphicClass_mem_integralRange_of_isTrivial ht
  · rintro ⟨a, rfl⟩
    exact exponentialClass_integral a

theorem ker_exponential :
    (exponential E M).ker =
      (singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1).range := by
  ext x
  change exponentialClass x = 1 ↔ _
  exact exponentialClass_eq_one_iff x

end PicardGroup

end ComplexGeometry
