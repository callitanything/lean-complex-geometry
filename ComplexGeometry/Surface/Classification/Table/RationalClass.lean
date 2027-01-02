module

public import ComplexGeometry.Surface.Classification.Table.Membership

import ComplexGeometry.Surface.Classification.Table.RationalNumbers
import ComplexGeometry.Surface.AlgebraicDimension.Two.RuledOrPlane
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.NegativeBetti
import ComplexGeometry.Surface.Classification.Table.PlaneOrRuling
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.ProjectivePlane.RationalDimension
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Characteristic numbers in the rational row
-/

@[expose] public noncomputable section

open Module TauCeti
open scoped ContDiff Manifold

namespace ComplexGeometry.MinimalModel

open scoped ProjectivePlane RiemannSphere ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

theorem plane_or_ruling_of_rational_surface (h : IsRationalSurface E X) :
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0 :=
  plane_or_rational_ruling_of_firstBettiNumber_zero M.finrank
    (M.firstBettiNumber_eq.symm.trans h.firstBettiNumber_eq_zero)
    ((M.negative_recognition_of_algebraicDimension_two h.algebraicDimension_eq_two).mpr
      h.kodairaDimension_eq_bot)

theorem plane_or_ruling_of_rational_class (h : M.HasClass .rational) :
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0 := by
  have hr : IsRationalSurface E M.Space := h
  exact plane_or_rational_ruling_of_firstBettiNumber_zero M.finrank hr.firstBettiNumber_eq_zero
    ((M.minimal.negative_recognition_of_algebraicDimension_two hr.algebraicDimension_eq_two).mpr
      hr.kodairaDimension_eq_bot)

theorem numbers_of_rational_surface (h : IsRationalSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 ∧
      (((bettiNumber X 2).toNat = 1 + M.steps ∧
        canonicalSquare X M.finrank = 9 - (M.steps : ℤ) ∧ eulerChar X = 3 + (M.steps : ℤ)) ∨
       ((bettiNumber X 2).toNat = 2 + M.steps ∧
        canonicalSquare X M.finrank = 8 - (M.steps : ℤ) ∧ eulerChar X = 4 + (M.steps : ℤ))) :=
  M.numbers_of_plane_or_rational_model (M.plane_or_ruling_of_rational_surface h)

theorem numbers_of_rational_class (h : M.HasClass .rational) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 ∧
      (((bettiNumber X 2).toNat = 1 + M.steps ∧
        canonicalSquare X M.finrank = 9 - (M.steps : ℤ) ∧ eulerChar X = 3 + (M.steps : ℤ)) ∨
       ((bettiNumber X 2).toNat = 2 + M.steps ∧
        canonicalSquare X M.finrank = 8 - (M.steps : ℤ) ∧ eulerChar X = 4 + (M.steps : ℤ))) :=
  M.numbers_of_plane_or_rational_model (M.plane_or_ruling_of_rational_class h)

theorem canonicalSquare_add_eulerChar_of_rational_class (h : M.HasClass .rational) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_plane_or_rational_model (M.plane_or_ruling_of_rational_class h)

end ComplexGeometry.MinimalModel
