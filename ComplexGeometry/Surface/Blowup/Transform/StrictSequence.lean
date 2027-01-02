module

import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import ComplexGeometry.Surface.Blowup.Transform.StrictTransformSupport
import ComplexGeometry.Surface.Blowup.Transform.StrictGenus
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The actual sections and multiplicities in a sequence of point blow-ups
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle PointBlowup Module
universe u

/-- Record the strict transform at each step and the multiplicities at
the successive centers, in order starting on the original surface. -/
inductive IsStrictTransformSequence {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    {X Y : Type} → [TopologicalSpace X] → [ChartedSpace E X] → [IsManifold 𝓘(ℂ,E) ∞ X] →
      [T2Space X] → [TopologicalSpace Y] → [ChartedSpace E Y] → [IsManifold 𝓘(ℂ,E) ∞ Y] →
      [T2Space Y] → {ι κ : Type u} → {L : LineCocycle E X ι} → {K : LineCocycle E Y κ} →
      L.sections → K.sections → List ℕ → (Y → X) → Prop where
  | refl {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
      [T2Space X] {ι : Type u} {L : LineCocycle E X ι} (s : L.sections) :
      IsStrictTransformSequence s s [] id
  | cons {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
      [T2Space X] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
      [T2Space Y] {ι κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E Y κ}
      {s : L.sections} {t : K.sections} {m : List ℕ}
      (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (ha : L.multiplicityAt s a ≠ ⊤)
      {q : Y → PointBlowup e a}
      (h : IsStrictTransformSequence (strictTransform e a s ha) t m q) :
      IsStrictTransformSequence s t ((L.multiplicityAt s a).toNat :: m) (blowdown e a ∘ q)

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {ι κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E Y κ}
  {s : L.sections} {t : K.sections} {m : List ℕ} {p : Y → X}

namespace IsStrictTransformSequence

theorem isBlowdownSequence (h : IsStrictTransformSequence s t m p) :
    IsBlowdownSequence E m.length p := by
  induction h with
  | refl => exact .refl _ _
  | cons e a _ _ ih =>
    rw [List.length_cons,add_comm]
    exact (IsBlowdownSequence.one (isPointBlowdown e a)).comp ih

theorem image_zeroSet (h : IsStrictTransformSequence s t m p) :
    p '' {y | t.val y = 0} = {x | s.val x = 0} := by
  induction h with
  | refl => exact image_id _
  | cons e a ha _ ih =>
    rw [image_comp,ih,image_strictTransform_zeroSet]

theorem dense_nonzero (h : IsStrictTransformSequence s t m p)
    (hd : Dense {x | s.val x ≠ 0}) : Dense {y | t.val y ≠ 0} := by
  induction h with
  | refl => exact hd
  | cons e a ha _ ih => exact ih (dense_ne_zero_strictTransform e a _ ha hd)

end IsStrictTransformSequence

end ComplexGeometry
