module

import ComplexGeometry.Surface.Intersection.RankOne.Complement
import ComplexGeometry.Surface.Intersection.Index.EffectiveOrthogonal
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Surface.AlgebraicDimension.EffectiveCriterion

/-!
# Excluding nonempty effective orthogonal divisors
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
  (hh : 0 < H.intersectionNumber d H)

include h hc hu hp hf hh

/-- The complement may meet the original divisor improperly. The
argument tests the square of the whole effective sum. -/
theorem nowhere_zero_of_orthogonal_or_excess {s : L.sections} (hs : s ≠ 0)
    (ho : H.intersectionNumber d L = 0) :
    (∀ x, s.val x ≠ 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hz : ∀ x, s.val x ≠ 0
  · exact Or.inl hz
  right
  obtain ⟨x,hx⟩ := not_forall.mp hz
  obtain ⟨R,r,hr,hR,he⟩ := exists_effective_orthogonal_complement h hc hu hp hf L
  let D := L.tensor R
  have hd : H.intersectionNumber d D = 0 := by
    dsimp only [D]
    rw [intersectionNumber_tensor_right,ho,hR,add_zero]
  have hi := he D.centered ((D.centeredIso.intersectionNumber_right d H).trans hd)
  rw [D.centeredIso.intersectionNumber_right] at hi
  have ha := algebraicDimension_eq_two_of_effective d hu hp
  have hv : (L.tensorSections R s r).val x = 0 := by
    rw [tensorSections_apply, not_ne_iff.mp hx, zero_mul]
  exact (orthogonal_negative_or_excess ha hh hd (tensorSections_ne_zero hs hr) hv).resolve_left
    hi.ge.not_gt

end ComplexGeometry.LineCocycle
