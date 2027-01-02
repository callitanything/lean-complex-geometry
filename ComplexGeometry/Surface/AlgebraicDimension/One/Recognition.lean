module

import ComplexGeometry.Surface.AlgebraicDimension.One.Classification
import ComplexGeometry.Surface.Kodaira.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
import ComplexGeometry.Torus.FirstBetti
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Recognition by Kodaira dimension and the first Betti number in algebraic dimension one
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

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem IsK3Surface.kodairaDimension_eq_zero (h : IsK3Surface E X) :
    kodairaDimension E X = 0 := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.compact
  exact kodairaDimension_eq_zero_of_torsion E X (show 0 < (1 : ℕ) by decide)
    (by simpa only [Nat.cast_one] using (canonicalOrder_eq_one_iff E X).mp h.2.1)

/-- The numerical tests distinguish the six classes. In Kodaira dimension
zero the first Betti number determines the surface type. -/
theorem IsMinimalSurface.recognition_of_algebraicDimension_one
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 1) :
    (IsProperlyEllipticSurface E X ↔ kodairaDimension E X = 1) ∧
      (IsClassVII E X ↔ kodairaDimension E X = ⊥) ∧
      (IsK3Surface E X ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0) ∧
      (IsSecondaryKodairaSurface E X ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1) ∧
      (IsPrimaryKodairaSurface E X ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3) ∧
      (IsComplexTorus E X ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4) := by
  have h := hm.classification_of_algebraicDimension_one ha
  have h₀ (hk : kodairaDimension E X = 0) :=
    ((h.resolve_left fun hp ↦ zero_ne_one (hk.symm.trans hp.2)).resolve_left
      fun hv ↦ by simpa [hk] using hv.2.1).2
  refine ⟨⟨fun hp ↦ hp.2,fun hk ↦
    ⟨isEllipticSurface_of_algebraicDimension_one hm.dimension ha,hk⟩⟩,
    ⟨fun hv ↦ hv.2.1,?_⟩,
    ⟨fun ht ↦ ⟨ht.kodairaDimension_eq_zero,ht.firstBettiNumber_eq_zero⟩,?_⟩,
    ⟨fun ht ↦ ⟨ht.kodairaDimension_eq_zero,ht.firstBettiNumber_eq_one⟩,?_⟩,
    ⟨fun ht ↦ ⟨ht.kodairaDimension_eq_zero,ht.2.1⟩,?_⟩,
    ⟨fun ht ↦ ⟨ht.hasTorusCover.kodairaDimension_eq_zero,
      ht.firstBettiNumber_surface hm.dimension⟩,?_⟩⟩
  · intro hk
    rcases h with h|h|h
    · simpa [hk] using h.2
    · exact h
    · simpa [hk] using h.1
  all_goals
    rintro ⟨hk,hb⟩
    rcases h₀ hk with ⟨h',hb',_⟩|⟨h',hb',_⟩|⟨h',hb',_⟩|⟨h',hb',_⟩ <;>
      first | exact h' | norm_num [hb] at hb'

end ComplexGeometry
