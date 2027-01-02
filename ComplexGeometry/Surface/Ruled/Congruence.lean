module

import ComplexGeometry.Surface.Ruled.NonNef
import ComplexGeometry.Surface.Intersection.RankOne.Congruence
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.MinimalModel.Square
import ComplexGeometry.Surface.MinimalModel.Meromorphic
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalZeroCase
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# A numerical obstruction to the rank one case on a minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
theorem MinimalModel.steps_mod_of_canonicalSquare {d : Module.finrank ℂ E = 2}
    (m : MinimalModel E M) (he : canonicalSquare M d % 8 = 2)
    (he' : canonicalSquare m.Space d % 8 = 1) :
    m.steps % 8 = 7 := by
  rw [m.canonicalSquare_eq] at he'
  omega

variable [ConnectedSpace M]

theorem MinimalModel.rational_bundle_of_congruence_or_excess {d : Module.finrank ℂ E = 2}
    (m : MinimalModel E M)
    (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥)
    (h : 0 < canonicalSquare M d) (he : canonicalSquare M d % 8 = 2)
    (hb : (bettiNumber M 2).toNat < 8) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
      ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      Module.finrank ℂ (J.cohomology 2) := by
  have ha' : algebraicDimension E m.Space = 2 := m.algebraicDimension_eq.symm.trans ha
  have hk' : kodairaDimension E m.Space = ⊥ := m.kodairaDimension_eq.symm.trans hk
  have h' : 0 < canonicalSquare m.Space d := by
    rw [m.canonicalSquare_eq]
    omega
  by_cases hn : (canonicalLine E m.Space).IsNefOnCurves d
  · rcases canonical_zero_case_or_excess ha' hn hk' with ⟨hz,_⟩ | hu
    · exact (h'.ne' hz).elim
    exact Or.inr hu
  rcases rational_bundle_or_rank_one_or_excess m.minimal hn with hu | hr | hu
  · exact Or.inl hu
  · rcases rank_one_congruence_or_excess ha' hr with ⟨hb',_,he'⟩ | hu
    · have ht := m.steps_mod_of_canonicalSquare he he'
      rw [m.steps_eq,hb'] at hb
      simp only [ENat.toNat_one] at hb
      omega
    exact Or.inr hu
  exact Or.inr hu

end ComplexGeometry
