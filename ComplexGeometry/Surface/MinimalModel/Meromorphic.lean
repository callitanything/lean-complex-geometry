module

public import ComplexGeometry.Manifold.Modification.MeromorphicDescent
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold
public import ComplexGeometry.Surface.MinimalModel.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The meromorphic field of a minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped RiemannSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [ConnectedSpace X] [ConnectedSpace Y] {p : X → Y}

omit [ConnectedSpace Y] in
theorem IsPointBlowdown.algebraicDimension_eq (h : IsPointBlowdown E p) :
    algebraicDimension E X = algebraicDimension E Y := by
  apply h.isModificationOffFinite.algebraicDimension_eq
  obtain ⟨e,_⟩ := h
  exact (PointBlowup.finrank_eq_two e).ge

theorem PointBlowup.algebraicDimension_eq (e : E ≃L[ℂ] ℂ × ℂ) (a : X) :
    algebraicDimension E (PointBlowup e a) = algebraicDimension E X :=
  (isPointBlowdown e a).algebraicDimension_eq

theorem IsBlowdownSequence.algebraicDimension_eq {n : ℕ} (h : IsBlowdownSequence E n p) :
    algebraicDimension E X = algebraicDimension E Y := by
  have hm := h.isModificationOffFinite
  cases h with
  | equiv φ =>
    exact le_antisymm (algebraicDimension_le_of_surjective φ.symm.contMDiff φ.symm.surjective)
      (algebraicDimension_le_of_surjective φ.contMDiff φ.surjective)
  | step h₁ _ =>
    obtain ⟨e,_⟩ := h₁
    exact hm.algebraicDimension_eq (PointBlowup.finrank_eq_two e).ge

variable (M : MinimalModel E X)

theorem MinimalModel.algebraicDimension_eq :
    algebraicDimension E X = algebraicDimension E M.Space :=
  M.sequence.algebraicDimension_eq

def MinimalModel.meromorphicEquiv :
    meromorphicFunctions E M.Space ≃ₐ[ℂ] meromorphicFunctions E X :=
  M.isModificationOffFinite.meromorphicEquiv M.finrank.ge

theorem MinimalModel.meromorphicEquiv_apply (f : meromorphicFunctions E M.Space) :
    M.meromorphicEquiv f = meromorphicFunctions.pullback M.holomorphic M.surjective f :=
  rfl

end ComplexGeometry
