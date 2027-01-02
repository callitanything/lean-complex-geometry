module

import ComplexGeometry.Surface.Intersection.RankOne.OddSquare
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# The canonical square modulo eight in the rank one case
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

private theorem odd_square_mod_eight {r : ℤ} (h : Odd r) : r^2 % 8 = 1 := by
  obtain ⟨s,rfl⟩ := h
  have he : ∃ t : ℤ, s = 2*t ∨ s = 2*t+1 := ⟨s/2,by omega⟩
  obtain ⟨t,rfl | rfl⟩ := he
  · rw [show (2*(2*t)+1)^2 = 1 + (2*t^2+t)*8 by ring]
    omega
  · rw [show (2*(2*t+1)+1)^2 = 1 + (2*t^2+3*t+1)*8 by ring]
    omega

theorem rank_one_congruence_or_excess (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (bettiNumber M 2 = 1 ∧ 0 < canonicalSquare M d ∧ canonicalSquare M d % 8 = 1) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases rank_one_generator_or_excess ha h with ⟨hb,_,_,r,_,ho,_,_,he,_⟩ | hu
  · exact Or.inl ⟨hb,h.1,by rw [he]; exact odd_square_mod_eight ho⟩
  exact Or.inr hu

end ComplexGeometry
