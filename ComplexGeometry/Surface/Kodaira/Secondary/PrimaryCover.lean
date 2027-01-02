module

import ComplexGeometry.Surface.Elliptic.Classification.TrivialCanonical
import ComplexGeometry.Surface.Kodaira.Secondary.CoverBettiExclusions
import ComplexGeometry.Surface.Elliptic.Classification.TorsionFactor
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# The primary surface on an unramified cover with trivial canonical bundle
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [PreconnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {π : Y → X} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ Y]
  (h₁ : firstBettiNumber X = 1) (ho : canonicalOrder E Y = 1)

include hπ h₁ ho

theorem IsEllipticSurface.primary_of_cover_of_canonicalOrder_one
    (h : IsEllipticSurface E Y) : IsPrimaryKodairaSurface E Y := by
  obtain ⟨hY,B,t,c,m,hT,hC,hB,hn,q,f⟩ := h
  rcases f.cases_of_canonicalOrder_one ho with ⟨_,hK⟩|⟨_,hp|ht⟩
  · have hb := firstBettiNumber_le_of_compact_localDiffeomorph hπ
    rw [h₁,hK.firstBettiNumber_eq_zero] at hb
    norm_num at hb
  · exact hp
  exact (not_torus_cover_of_firstBettiNumber_one hπ hY.dimension h₁ ht.hasTorusCover).elim

/-- The curve map downstairs need only be surjective. Its composite
with the covering is passed through the connected factor. -/
theorem primary_of_cover_of_curve_map
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] {p : X → B} (d : finrank ℂ E = 2)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) :
    IsPrimaryKodairaSurface E Y := by
  have ht := isEllipticSurface_of_canonicalOrder_pos (hp.comp hπ.contMDiff) d
    (show 0 < canonicalOrder E Y by omega) (hs.comp (surjective_of_compact_localDiffeomorph hπ))
  exact ht.primary_of_cover_of_canonicalOrder_one hπ h₁ ho

end ComplexGeometry
