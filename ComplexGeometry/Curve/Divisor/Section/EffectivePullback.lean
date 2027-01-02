module

public import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Curve.Point.Divisor
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Pullback of a nonempty effective divisor is non-torsion
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [PreconnectedSpace X]
  (hs : Surjective p)

include hs

theorem not_isOfFinOrder_pullback_of_section {ι : Type*} {L : LineCocycle F B ι}
    (s : L.sections) (h : s ≠ 0) (hz : ∃ b, s.val b = 0) :
    ¬ IsOfFinOrder (pullback hp L.picardClass) := by
  intro ht
  have hT : (L.pullback hp).IsTorsion := by
    apply (L.pullback hp).isTorsion_iff_isOfFinOrder.mpr
    rwa [← pullback_picardClass hp L]
  have hn : L.pullbackSections hp s ≠ 0 := by
    intro he
    apply h
    apply L.pullbackSections_injective hp hs
    simpa only [map_zero] using he
  obtain ⟨b, hb⟩ := hz
  obtain ⟨x, hx⟩ := hs b
  apply hT.nowhere_zero hn x
  simpa only [LineCocycle.pullbackSections_apply, hx] using hb

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [T1Space C]
  [IsManifold 𝓘(ℂ) ∞ C] {q : X → C} (hq : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ q)

omit hs in
omit [T1Space C] in
theorem not_isOfFinOrder_pullback_point (hsq : Surjective q) (b : C) :
    ¬ IsOfFinOrder (pullback hq (CurveDivisor.line (CurveDivisor.point b)).picardClass) := by
  exact not_isOfFinOrder_pullback_of_section hq hsq
    (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b))
    (CurveDivisor.isPointSection b).ne_zero ⟨b, (CurveDivisor.isPointSection b).at_point⟩

end PicardGroup

end ComplexGeometry
