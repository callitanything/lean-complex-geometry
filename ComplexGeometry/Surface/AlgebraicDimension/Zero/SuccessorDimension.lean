module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.AdjointPart
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SuccessorTwist
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalSquare
import ComplexGeometry.Surface.AlgebraicDimension.Zero.GenusOnePart
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import ComplexGeometry.Surface.AlgebraicDimension.Zero.NumericalTwist
import ComplexGeometry.Surface.Divisor.Cohomology.AdjointRestriction

/-!
# The successor power of an adjoint line in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsMinimalSurface

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hs : s ≠ 0) (hF : 0 ≤ F.intersectionNumber hm.dimension F)
  {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)

include hm ha hs hF hp hu

/-- Compare the successor power with the canonical line by adding
the effective divisor given by the chosen pluricanonical section
and the successor multiple of the auxiliary divisor. -/
theorem three_terms_successor :
    let K := canonicalLine E X
    let B := (K.tensor F).power (↑(m + 1 : ℕ))
    (finrank ℂ B.sections : ℤ) - finrank ℂ (B.cohomology 1) + finrank ℂ (B.cohomology 2) =
      (finrank ℂ K.sections : ℤ) - finrank ℂ (K.cohomology 1) + finrank ℂ (K.cohomology 2) := by
  intro K B
  have hk : kodairaDimension E X ≠ ⊥ :=
    kodairaDimension_ne_bot_iff_exists_section.mpr ⟨m,hp,u,hu⟩
  apply three_terms_of_nonneg hm.dimension ha
    (tensorSections_ne_zero hu (powSection_ne_zero hs (m + 1)))
  · rw [intersectionNumber_tensor_right,intersectionNumber_power_right,
      intersectionNumber_power_right,hm.canonical_intersection_eq_zero ha hk,
      intersectionNumber_eq_zero_of_algebraicDimension_zero hm.dimension ha hs hF]
    simp
  · unfold B K
    simp only [picardClass_tensor,picardClass_power,zpow_natCast,mul_pow,pow_succ]
    ac_rfl

/-- If the second cohomology disappears on adding the auxiliary part,
the first cohomology of the successor power contains a nonzero class
as soon as the canonical second cohomology is nonzero. -/
theorem finrank_one_successor_pos (D : IsCompactDivisor s)
    (hc : D.IsNumericallyConnected hm.dimension)
    (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hz : Subsingleton (((canonicalLine E X).tensor F).cohomology 2)) :
    0 < finrank ℂ ((((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))).cohomology 1) := by
  have hk : kodairaDimension E X ≠ ⊥ :=
    kodairaDimension_ne_bot_iff_exists_section.mpr ⟨m,hp,u,hu⟩
  have hlt : finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) <
      finrank ℂ ((canonicalLine E X).cohomology 2) := by
    rw [finrank_zero_of_subsingleton]
    exact h₂
  exact D.finrank_one_pos_of_trivial hm.dimension _ hc
    (arithmeticGenus_eq_one_of_nonneg hm.dimension ha hs hF)
    (hm.trivial_adjoint_powers_of_drop ha hk hs hF D hc hlt (m + 1))
    (subsingleton_successor_sub_divisor hm.dimension hu hs hz hp)

end ComplexGeometry.IsMinimalSurface
