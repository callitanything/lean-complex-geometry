module

public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A minimal model with its projection and a finite blow-down sequence
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe w

/-- A minimal target together with the map from the original surface.
The sequence certifies that each step blows down a single point blow-up. -/
structure MinimalModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Type w)
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] where
  /-- The minimal surface obtained by the sequence of point contractions. -/
  Space : Type w
  [topology : TopologicalSpace Space]
  [charts : ChartedSpace E Space]
  [manifold : IsManifold 𝓘(ℂ,E) ∞ Space]
  [hausdorff : T2Space Space]
  /-- The target contains no exceptional curve of the first kind. Its dimension proof is
  `M.minimal.dimension` for a model `M`. -/
  minimal : IsMinimalSurface E Space
  /-- The map from the original surface to the minimal surface, given by the contractions. -/
  projection : X → Space
  /-- The number of point contractions in `sequence`. -/
  steps : ℕ
  sequence : IsBlowdownSequence E steps projection

attribute [instance] MinimalModel.topology MinimalModel.charts MinimalModel.manifold
  MinimalModel.hausdorff

namespace MinimalModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type w}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]

@[expose] def of_minimal (h : IsMinimalSurface E X) : MinimalModel E X where
  Space := X
  minimal := h
  projection := id
  steps := 0
  sequence := .refl E X

@[expose] def precompose (N : MinimalModel E Y) {p : X → Y} (hp : IsPointBlowdown E p) :
    MinimalModel E X where
  Space := N.Space
  minimal := N.minimal
  projection := N.projection ∘ p
  steps := N.steps + 1
  sequence := .step hp N.sequence

variable (M : MinimalModel E X)

theorem isModificationOffFinite : IsModificationOffFinite E M.projection :=
  M.sequence.isModificationOffFinite

theorem holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ M.projection := M.sequence.holomorphic

theorem proper : IsProperMap M.projection := M.sequence.proper

theorem surjective : Surjective M.projection := M.sequence.surjective

instance [CompactSpace X] : CompactSpace M.Space :=
  M.surjective.compactSpace M.holomorphic.continuous

instance [ConnectedSpace X] : ConnectedSpace M.Space :=
  M.surjective.connectedSpace M.holomorphic.continuous

theorem exists_equiv_of_minimal (h : IsMinimalSurface E X) :
    ∃ φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ M.Space, (φ : X → M.Space) = M.projection :=
  M.sequence.exists_equiv_of_minimal h

end MinimalModel

end ComplexGeometry
