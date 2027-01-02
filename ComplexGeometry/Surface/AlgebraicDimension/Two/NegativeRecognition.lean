module

import ComplexGeometry.Surface.AlgebraicDimension.Two.SphereBundle
import ComplexGeometry.Surface.ProjectivePlane.CanonicalVanishing
import ComplexGeometry.Surface.AlgebraicDimension.Two.Negative
import ComplexGeometry.Surface.MinimalModel.Meromorphic
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.ProjectivePlane.Charts

/-!
# Recognizing the negative row of the classification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- The geometric alternatives in the negative row imply vanishing of
every positive plurigenus independently of minimality or algebraic dimension. -/
theorem kodairaDimension_eq_bot_of_ruled_or_plane (d : finrank ℂ E = 2)
    (h : (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) :
    kodairaDimension E X = ⊥ := by
  rcases h with ⟨B,t,c,a,hT,hK,hC,hN,p,hp⟩ | he
  · exact hp.kodairaDimension_eq_bot_of_sphere d
  obtain ⟨e⟩ := he
  exact ProjectivePlane.kodairaDimension_eq_bot_of_plane e d

theorem IsMinimalSurface.negative_recognition_of_algebraicDimension_two_or_obstruction
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2) :
    (((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ↔
      kodairaDimension E X = ⊥) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) := by
  by_cases hk : kodairaDimension E X = ⊥
  · rcases hm.ruled_or_plane_of_algebraicDimension_two_or_obstruction ha hk with h | he
    · exact .inl ⟨fun _ ↦ hk,fun _ ↦ h⟩
    exact .inr he
  exact .inl ⟨kodairaDimension_eq_bot_of_ruled_or_plane hm.dimension,fun h ↦ (hk h).elim⟩

/-- The condition is tested on the source, even for a nontrivial sequence
of blowdowns. -/
theorem MinimalModel.negative_recognition_of_algebraicDimension_two_or_obstruction
    (M : MinimalModel E X) (ha : algebraicDimension E X = 2) :
    (((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ↔
      kodairaDimension E X = ⊥) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) := by
  rw [M.kodairaDimension_eq]
  exact M.minimal.negative_recognition_of_algebraicDimension_two_or_obstruction
    (M.algebraicDimension_eq.symm.trans ha)

end ComplexGeometry
