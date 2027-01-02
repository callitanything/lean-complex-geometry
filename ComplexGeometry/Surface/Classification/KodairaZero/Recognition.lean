module

import ComplexGeometry.Torus.FirstBetti
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.EllipticBundle.Order

/-!
# Separating the four cases by the first Betti number and canonical order
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X)

include h

theorem canonicalOrder_pos_of_k3_enriques_bielliptic_or_torus :
    0 < canonicalOrder E X := by
  rcases h with h | h | h | h
  · rw [h.2.1]; decide
  · rw [h.2.2]; decide
  · have := h.canonicalOrder_cases
    omega
  rw [h.canonicalOrder_eq_one]
  decide

include d in
theorem recognition_of_k3_enriques_bielliptic_or_torus :
    (IsK3Surface E X ↔ firstBettiNumber X = 0 ∧ canonicalOrder E X = 1) ∧
      (IsEnriquesSurface E X ↔ firstBettiNumber X = 0 ∧ canonicalOrder E X = 2) ∧
      (IsBiellipticSurface E X ↔ firstBettiNumber X = 2) ∧
      (IsComplexTorus E X ↔ firstBettiNumber X = 4) := by
  refine ⟨⟨fun a ↦ ⟨a.firstBettiNumber_eq_zero,a.2.1⟩,?_⟩,
    ⟨fun a ↦ a.2,?_⟩,⟨fun a ↦ a.2.1,?_⟩,⟨fun a ↦ a.firstBettiNumber_surface d,?_⟩⟩
  · rintro ⟨hb,ht⟩
    rcases h with a | a | a | a
    · exact a
    · have := a.2.2
      norm_num [ht] at this
    · have := a.2.1
      norm_num [hb] at this
    have := a.firstBettiNumber_surface d
    norm_num [hb] at this
  · rintro ⟨hb,ht⟩
    rcases h with a | a | a | a
    · have := a.2.1
      norm_num [ht] at this
    · exact a
    · have := a.2.1
      norm_num [hb] at this
    have := a.firstBettiNumber_surface d
    norm_num [hb] at this
  all_goals
    intro hb
    rcases h with a | a | a | a
    · have := a.firstBettiNumber_eq_zero
      norm_num [hb] at this
    · have := a.2.1
      norm_num [hb] at this
    · first | exact a | have := a.2.1; norm_num [hb] at this
    first | exact a | have := a.firstBettiNumber_surface d; norm_num [hb] at this

end ComplexGeometry
