module

import ComplexGeometry.Surface.Intersection.Pairing.Projection
import ComplexGeometry.Surface.Intersection.Cycle.ProperPullback
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Intersection.RankOne.PositiveSquare
import ComplexGeometry.LineBundle.Canonical.Jacobian
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# Canonical self-intersection on a finite unramified cover of a numerical rank one surface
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
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

theorem intersectionNumber_pullback_rank_one (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) {ι : Type} (A : LineCocycle E M ι)
    {κ : Type*} (P : LineCocycle E Y κ) :
    canonicalSquare M d * (A.pullback hp).intersectionNumber d P =
      (canonicalLine E M).intersectionNumber d A *
        ((canonicalLine E M).pullback hp).intersectionNumber d P := by
  obtain ⟨B,hB⟩ := exists_intersectionNumber_pushforward d h₂ hp P
  rw [hB,hB]
  exact rank_one_pairing_of_centered he A B

theorem canonicalSquare_cover_of_rank_one (ha : algebraicDimension E M = 2)
    (h₂ : Subsingleton (holomorphicCohomology E M 2)) (h : 0 < canonicalSquare M d)
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    canonicalSquare Y d = n * canonicalSquare M d := by
  obtain ⟨A,s,t,hs,hf,_,ha',_⟩ := exists_positive_pencil d ha
  let K := canonicalLine E M
  let P := A.pullback hp.contMDiff
  let R := K.pullback hp.contMDiff
  have hscl : P.intersectionNumber d P = n * A.intersectionNumber d A :=
    intersectionNumber_pullback_of_finite_commonZeros d hp hn hc hs hf
  have h₁ := intersectionNumber_pullback_rank_one h₂ he hp.contMDiff A P
  have h₂' := intersectionNumber_pullback_rank_one h₂ he hp.contMDiff A R
  have hY : canonicalSquare Y d = R.intersectionNumber d R := by
    rw [canonicalSquare,← (jacobianIso hp).intersectionNumber_left d,
      ← (jacobianIso hp).intersectionNumber_right d]
  rw [hY]
  apply mul_left_cancel₀ (mul_pos h ha').ne'
  calc
    _ = (K.intersectionNumber d A * K.intersectionNumber d A) *
        R.intersectionNumber d R := by rw [rank_one_pairing_of_centered he A A]
    _ = K.intersectionNumber d A * (canonicalSquare M d * P.intersectionNumber d R) :=
      by rw [mul_assoc,← h₂']
    _ = canonicalSquare M d * (K.intersectionNumber d A * R.intersectionNumber d P) :=
      by rw [intersectionNumber_comm d P R,mul_left_comm]
    _ = canonicalSquare M d * (canonicalSquare M d * P.intersectionNumber d P) :=
      by rw [← h₁]
    _ = _ := by rw [hscl]; ring

end ComplexGeometry
