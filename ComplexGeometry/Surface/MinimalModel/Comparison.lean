module

import ComplexGeometry.Surface.MinimalModel.Factorization
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The map between two minimal targets of the same surface

The comparison commutes with the given maps from the source. Consequently
it is unique even if the minimal targets have nontrivial automorphisms.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsBlowdownSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y Z : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]

  [FiniteDimensional ℂ E] [hX : PreconnectedSpace X]
  {p : X → Y} {q : X → Z} {n d : ℕ} (hp : IsBlowdownSequence E n p)
  (hq : IsBlowdownSequence E d q) (hy : IsMinimalSurface E Y) (hz : IsMinimalSurface E Z)

include hp hq hy hz

theorem comparison_of_section {m : ℕ} (hm : 0 < m)
    {s : ((canonicalLine E X).power (m : ℤ)).sections} (hs : s ≠ 0) :
    n = d ∧ ∃! φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z, ∀ x, φ (p x) = q x := by
  obtain ⟨k,r,hk,hr,he⟩ := hq.factor_of_section hz hm hs hp
  have hk0 := hr.length_eq_zero_of_minimal hy
  obtain ⟨φ,hφ⟩ := hr.exists_equiv_of_minimal hy
  have H (x : X) : φ (p x) = q x := (congrFun hφ (p x)).trans (congrFun he x)
  refine ⟨by omega,φ,H,fun ψ hψ ↦ ?_⟩
  ext y
  obtain ⟨x,rfl⟩ := hp.surjective y
  exact (hψ x).trans (H x).symm

omit hX in
theorem comparison [CompactSpace X] [ConnectedSpace X] (hk : kodairaDimension E X ≠ ⊥) :
    n = d ∧ ∃! φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z, ∀ x, φ (p x) = q x := by
  obtain ⟨m,hm,s,hs⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  exact hp.comparison_of_section hq hy hz hm hs

end IsBlowdownSequence

end ComplexGeometry
