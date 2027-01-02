module

import ComplexGeometry.Surface.AlgebraicDimension.One.VerticalExceptionalCurve
import ComplexGeometry.Surface.AlgebraicDimension.One.FactorDescent
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.Manifold.Modification.Comparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Descent to the same base through a sequence of point blowdowns
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [hK : CompactSpace X] [hC : ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {π : X → Y}

include f ha

theorem existsUnique_descend_of_pointBlowdown (hπ : IsPointBlowdown E π) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p :=
  f.existsUnique_descend_of_fibers ha hπ.isModificationOffFinite fun _ _ h ↦
    f.eq_of_pointBlowdown ha hπ h

/-- The bottom curve is fixed throughout the sequence, including the
biholomorphism at its end. -/
theorem existsUnique_descend_of_blowdownSequence {n : ℕ} (hπ : IsBlowdownSequence E n π) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p := by
  revert hK hC p f ha
  induction hπ with
  | equiv φ =>
    intro hK hC p f ha
    exact f.existsUnique_descend_of_fibers ha (.of_equiv φ) fun x y h ↦
      congrArg _ (φ.injective h)
  | step hρ hσ ih =>
    intro hK hC p f ha
    have h := hρ.isModificationOffFinite
    let := h.surjective.compactSpace h.holomorphic.continuous
    let := h.surjective.connectedSpace h.holomorphic.continuous
    obtain ⟨q,⟨hq,he⟩,_⟩ := f.existsUnique_descend_of_pointBlowdown ha hρ
    have hu := (algebraicDimension_le_of_surjective h.holomorphic h.surjective).trans ha
    obtain ⟨r,⟨hr,he'⟩,_⟩ := ih hq hu
    have he'' := (congrArg (fun z ↦ z ∘ _) he').trans he
    exact ⟨r,⟨hr,he''⟩,fun _ hv ↦
      (hσ.surjective.comp h.surjective).injective_comp_right (hv.2.trans he''.symm)⟩

end ComplexGeometry.IsEllipticFibration
