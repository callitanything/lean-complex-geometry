module

import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
import ComplexGeometry.Surface.Ruled.Rational.FiberNumbers
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.LineBundle.Chern.RationalChern

/-!
# A rational first Chern obstruction to a ruling
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsRuledSurface.canonical_rationalFirstChern_ne_zero {g : ℕ}
    (h : IsRuledSurface E X g) : (canonicalLine E X).rationalFirstChern ≠ 0 := by
  obtain ⟨hX,B,_,_,_,_,_,_,_,p,_,hp⟩ := h
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  intro hz
  have hk := (hp.sphere_fiber_numbers hX.dimension b).2.2.2
  rw [LineCocycle.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero _ hz] at hk
  norm_num at hk

end ComplexGeometry
