module

import ComplexGeometry.Surface.Classification.Table.VanishingIntersection
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.MinimalModel.MinimalSurface
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerBetti

/-!
# Rows with vanishing Euler and rational canonical classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- The two vanishing conditions force minimality and exclude the
rational and ruled rows. The dimension bound excludes the two rows of
positive Kodaira dimension. -/
theorem zero_euler_cases_of_hasClass (d : finrank ℂ E = 2)
    (hK : (canonicalLine E X).rationalFirstChern = 0)
    (he : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
      eulerChar X = 0)
    (hk : kodairaDimension E X ≤ 0) {c : SurfaceClass}
    (hc : (MinimalModel.of_minimal (isMinimalSurface_of_rationalFirstChern_eq_zero d hK)).HasClass c) :
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  have hb : firstBettiNumber X ≠ 0 := by
    intro hz
    have h : 2 ≤ eulerChar X := two_le_eulerChar_of_firstBettiNumber_zero d hz
    change eulerChar X = 0 at he
    omega
  have hh := MinimalModel.matches_of_hasClass _ hc
  cases c <;> simp only [SurfaceClass.Matches] at hh
  · exact (hb hh.2).elim
  · have hv : IsClassVII E X := hc
    exact Or.inr (Or.inr (Or.inr ⟨hv,hv.eulerChar_eq_zero_iff.mp ((topologicalEulerChar_eq_eulerChar X).trans he)⟩))
  · obtain ⟨g,_,hg⟩ := (show ∃ g : ℕ, 0 < g ∧ IsRuledSurface E X g from hc)
    exact (hg.canonical_rationalFirstChern_ne_zero hK).elim
  · exact (hb hh.2.1).elim
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact (hb hh.2.1).elim
  · exact Or.inl hc
  · rw [hh] at hk
    exact (not_le_of_gt (show (0 : ℕ∞) < 1 by decide) (WithBot.coe_le_coe.mp hk)).elim
  · rw [hh] at hk
    exact (not_le_of_gt (show (0 : ℕ∞) < 2 by decide) (WithBot.coe_le_coe.mp hk)).elim

end ComplexGeometry
