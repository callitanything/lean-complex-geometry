module

import ComplexGeometry.Surface.Intersection.RankOne.Residual
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor

/-!
# An effective complement on the orthogonal lines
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
variable {ν : Type*} {F : LineCocycle E M ν} {u : F.sections}
  (h : (H.power (-1)).IsNefOnCurves d)
  (hc : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → H.intersectionNumber d C.reducedLine < 0 →
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        C.reducedLine.intersectionNumber d B = 0)
  (hu : Dense {x | u.val x ≠ 0}) (hp : 0 < F.intersectionNumber d F)
  (hf : ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
      F.intersectionNumber d B = 0)

include h hc hu hp hf

/-- Twist the inverse of the given line by a positive effective line
and retain only a residual divisor of degree zero. -/
theorem exists_effective_orthogonal_complement (L : LineCocycle E M ι) :
    ∃ (R : LineCocycle E M M) (r : R.sections), r ≠ 0 ∧
      H.intersectionNumber d R = 0 ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        (L.tensor R).intersectionNumber d B = 0 := by
  obtain ⟨n,t,ht⟩ := (eventually_nonzero_twist d (L.power (-1)) hu hp).exists
  obtain ⟨R,r,hr,ho,he⟩ := exists_orthogonal_residual h hc
    (L := L.homLine (F.power n)) ht
  refine ⟨R,r,hr,ho,fun B hb ↦ ?_⟩
  rw [intersectionNumber_tensor_left,he B hb,intersectionNumber_homLine_left,
    intersectionNumber_power_left,hf B hb,mul_zero,zero_sub,add_neg_cancel]

end ComplexGeometry.LineCocycle
