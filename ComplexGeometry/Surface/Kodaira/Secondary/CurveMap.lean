module

import ComplexGeometry.Surface.Kodaira.Secondary.PrimaryCover
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Secondary Kodaira surfaces among compact surfaces mapping onto a curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (d : finrank ℂ E = 2)

include hp d

/-- A finite positive canonical order and first Betti number one detect
the secondary case on a surface admitting a surjection to a curve. -/
theorem isSecondaryKodairaSurface_of_curve_map (hs : Surjective p)
    (h₁ : firstBettiNumber X = 1) (ht : 0 < canonicalOrder E X) :
    IsSecondaryKodairaSurface E X := by
  obtain ⟨Y,t,c,m,π,hT,hC,hY,_,hsπ,hπ,ho,_⟩ := exists_cyclic_canonical_cover E X ht
  refine ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,?_,Y,t,c,
    primary_of_cover_of_curve_map hπ h₁ ho d hp hs,π,hπ,hsπ⟩
  intro h
  rw [h.2.1] at h₁
  norm_num at h₁

theorem isSecondaryKodairaSurface_iff_of_curve_map (hs : Surjective p) :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ 0 < canonicalOrder E X := by
  constructor
  · intro h
    exact ⟨h.firstBettiNumber_eq_one,by have := h.canonicalOrder_cases; omega⟩
  exact fun h ↦ isSecondaryKodairaSurface_of_curve_map hp d hs h.1 h.2

end ComplexGeometry
