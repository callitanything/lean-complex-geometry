module

import ComplexGeometry.Surface.Blowup.Pencil.EulerExclusion
import ComplexGeometry.Surface.Blowup.Pencil.BasePointSquare
import ComplexGeometry.Surface.Blowup.Pencil.Elliptic
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# The rank-one anticanonical pencil forces a failure of duality
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

/-- In the rank-one numerical setting the pencil would force an excess
of second cohomology for a line bundle on the original surface. -/
theorem line_excess_of_anticanonical_pencil (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1)
    (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    {ι : Type*} {H : LineCocycle E M ι} (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (hf : finrank ℂ H.sections = 2) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  have hk : (canonicalLine E M).intersectionNumber d H = -1 := by
    obtain ⟨j⟩ := hK
    rw [j.intersectionNumber_left,intersectionNumber_power_left,hu,mul_one]
  obtain ⟨a,s,t,D,hs,hn,hst,_⟩ := exists_resolved_elliptic_pencil e hu hk hp hf
  refine (D.exists_nonvanishing_square_or_excess ha hq h hu hk hp hf).resolve_left ?_
  rintro ⟨u,hv⟩
  exact hv (D.square_vanishes_at_base_of_betti hu hp hs hn hst hK h₁ h₂ u)

end ComplexGeometry.PointBlowup
