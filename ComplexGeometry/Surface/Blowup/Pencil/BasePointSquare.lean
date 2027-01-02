module

import ComplexGeometry.Surface.Blowup.Pencil.RegularRestriction
import ComplexGeometry.Surface.Intersection.RankOne.SectionBound
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# Removing the base point with the second power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)

include D in
theorem exists_nonvanishing_square_or_excess (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M (finrank_eq_two e) ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber (finrank_eq_two e) C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M (finrank_eq_two e) * A.intersectionNumber (finrank_eq_two e) B =
        (canonicalLine E M).intersectionNumber (finrank_eq_two e) A * (canonicalLine E M).intersectionNumber (finrank_eq_two e) B)))
    (hu : H.intersectionNumber (finrank_eq_two e) H = 1) (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (h₂ : finrank ℂ H.sections = 2) :
    (∃ u : (H.power 2).sections, u.val a ≠ 0) ∨
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have hl : H.intersectionNumber (finrank_eq_two e) (H.power 2) = 2 := by
    rw [intersectionNumber_power_right,hu,mul_one]
  rcases section_bound_of_rank_one_or_excess ha hq h hu (by omega)
    (show 0 ≤ H.intersectionNumber (finrank_eq_two e) (H.power 2) by omega) with h₄ | he
  · left
    by_contra! hz
    have h₃ := D.finrank_square_le hu hp hk hz
    rw [hl,hk] at h₄
    omega
  · exact Or.inr he

end ComplexGeometry.PointBlowup.PencilResolution
