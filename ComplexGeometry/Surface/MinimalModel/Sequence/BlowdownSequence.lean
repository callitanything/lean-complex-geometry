module

public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
import ComplexGeometry.Manifold.Modification.Comparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A finite sequence of point blow-downs

Record the actual composite and the number of steps. The zero-step case
allows a biholomorphic identification of the last surface.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe w

/-- A composition of exactly the stated number of point blow-downs,
up to a biholomorphic identification of the target. -/
inductive IsBlowdownSequence (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    {X Y : Type w} → [TopologicalSpace X] → [ChartedSpace E X] → [IsManifold 𝓘(ℂ,E) ∞ X] → [T2Space X] →
      [TopologicalSpace Y] → [ChartedSpace E Y] → [IsManifold 𝓘(ℂ,E) ∞ Y] → [T2Space Y] → ℕ → (X → Y) → Prop where
  | equiv {X Y : Type w}
      [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
      [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
      (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) :
      IsBlowdownSequence E 0 (φ : X → Y)
  | step {X Y Z : Type w}
      [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
      [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
      [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]
      {n : ℕ} {p : X → Y} {q : Y → Z} (hp : IsPointBlowdown E p)
      (hq : IsBlowdownSequence E n q) :
      IsBlowdownSequence E (n+1) (q ∘ p)

namespace IsBlowdownSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type w}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]

variable {n : ℕ} {p : X → Y}

theorem refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Type w)
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] : IsBlowdownSequence E 0 (id : X → X) :=
  .equiv (Diffeomorph.refl _ _ _)

theorem one (hp : IsPointBlowdown E p) : IsBlowdownSequence E 1 p :=
  .step (p := p) (q := id) hp (refl E Y)

theorem isModificationOffFinite (h : IsBlowdownSequence E n p) : IsModificationOffFinite E p := by
  induction h with
  | equiv φ => exact .of_equiv φ
  | step hp _ ih => exact ih.comp hp.isModificationOffFinite

theorem holomorphic (h : IsBlowdownSequence E n p) : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p :=
  h.isModificationOffFinite.holomorphic

theorem surjective (h : IsBlowdownSequence E n p) : Surjective p :=
  h.isModificationOffFinite.surjective

theorem proper (h : IsBlowdownSequence E n p) : IsProperMap p :=
  h.isModificationOffFinite.proper

end IsBlowdownSequence

end ComplexGeometry
