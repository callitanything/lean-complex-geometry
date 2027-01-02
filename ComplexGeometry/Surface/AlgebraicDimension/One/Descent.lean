module

import ComplexGeometry.Surface.AlgebraicDimension.One.Blowdown
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.AlgebraicDimension.One.BlowdownSequence
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# The elliptic fibration on the original surface and on a given minimal model
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 1)

include ha

theorem algebraicDimension_eq_one : algebraicDimension E M.Space = 1 :=
  M.sequence.algebraicDimension_eq_one M.finrank ha

/-- Every elliptic fibration downstairs obtained from the chosen map is
relatively minimal. Its base and the identification with the original
map are fixed in the uniqueness assertion. -/
theorem existsUnique_elliptic_descend
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] {p : X → B} (f : IsEllipticFibration E p) :
    ∃! q : M.Space → B, IsEllipticFibration E q ∧ IsRelativelyMinimal E q ∧
      q ∘ M.projection = p := by
  obtain ⟨q,⟨hq,he⟩,hu⟩ := f.existsUnique_descend_of_blowdownSequence ha.le M.sequence
  exact ⟨q,⟨hq,M.minimal.isRelativelyMinimal q,he⟩,fun _ h ↦ hu _ ⟨h.1,h.2.2⟩⟩

theorem exists_elliptic_factor :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (q : M.Space → B), IsEllipticFibration E q ∧ IsRelativelyMinimal E q ∧
        IsEllipticFibration E (q ∘ M.projection) := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,q,hq,h⟩ := M.sequence.exists_elliptic_factor M.finrank ha
  exact ⟨B,t,c,m,hT,hK,hC,hn,q,hq,M.minimal.isRelativelyMinimal q,h⟩

end ComplexGeometry.MinimalModel
