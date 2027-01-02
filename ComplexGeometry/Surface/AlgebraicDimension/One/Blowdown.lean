module

import ComplexGeometry.Surface.AlgebraicDimension.One.BlowdownSequence
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.AlgebraicDimension
import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Algebraic dimension one is preserved by any sequence of point blowdowns
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsBlowdownSequence

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {π : X → Y} {n : ℕ} (hπ : IsBlowdownSequence E n π)

include hπ

theorem algebraicDimension_eq_one [ConnectedSpace Y] (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X = 1) : algebraicDimension E Y = 1 := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,f⟩ := exists_ellipticFibration_of_algebraicDimension_one d ha
  obtain ⟨q,⟨hq,_⟩,_⟩ := f.existsUnique_descend_of_blowdownSequence ha.le hπ
  have hu := algebraicDimension_le_of_surjective hπ.holomorphic hπ.surjective
  exact (hu.trans ha.le).antisymm (one_le_algebraicDimension_of_curve_map hq.holomorphic hq.surjective)

/-- The factor is defined on the given target, with the same base as
the original fibration. No choice of contraction centers is required. -/
theorem exists_elliptic_factor (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 1) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (q : Y → B), IsEllipticFibration E q ∧ IsEllipticFibration E (q ∘ π) := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,f⟩ := exists_ellipticFibration_of_algebraicDimension_one d ha
  obtain ⟨q,⟨hq,he⟩,_⟩ := f.existsUnique_descend_of_blowdownSequence ha.le hπ
  exact ⟨B,t,c,m,hT,hK,hC,hn,q,hq,he.symm ▸ f⟩

end ComplexGeometry.IsBlowdownSequence
