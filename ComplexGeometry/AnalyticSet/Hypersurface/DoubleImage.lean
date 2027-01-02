module

import ComplexGeometry.AnalyticSet.Hypersurface.FiniteUnion
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceDescent
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfacePullback

/-!
# Images of analytic hypersurfaces under a two-sheeted projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ Y] {p : Y → M} {S : Set Y}

/-- No choice of local inverse branches on the target is required.
The two representatives may coincide. -/
theorem IsAnalyticHypersurface.image_of_pair (h : IsAnalyticHypersurface E S)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y) :
    IsAnalyticHypersurface F (p '' S) := by
  have he : p ⁻¹' (p '' S) = S ∪ σ ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      rcases (hpair x y).mp he.symm with rfl | rfl
      · exact Or.inl hy
      exact Or.inr hy
    · rintro (hx | hx)
      · exact ⟨x,hx,rfl⟩
      exact ⟨σ x,hx,((hpair x (σ x)).mpr (Or.inr rfl)).symm⟩
  rw [← isAnalyticHypersurface_preimage_iff hp hs,he]
  exact h.union (h.preimage_of_localDiffeomorph hσ)

end ComplexGeometry
