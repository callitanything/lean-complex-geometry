module

public import ComplexGeometry.Surface.Resolution.Equation.CenteredPlaneChart
public import ComplexGeometry.Topology.PointReplacement.ReplacementMap

/-!
# The topological blow-up of a complex surface at a point

Directions matter only on the domain of the centered chart. The projection
is proper even if the surface is noncompact.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)

/-- The blow-up at a point, constructed in a chart with a linear coordinate system. -/
abbrev PointBlowup :=
  PointReplacement a (PointBlowup.centeredChart e a).source
    (PointBlowup.slope ∘ PointBlowup.centeredChart e a)

namespace PointBlowup

/-- The projection from the point blow-up to its original space. -/
abbrev blowdown : PointBlowup e a → X := PointReplacement.base

/-- The parametrized exceptional fiber over the center. -/
abbrev exceptional : RiemannSphere → PointBlowup e a := PointReplacement.exceptional

/-- The inverse off the center, with an arbitrary value at the center. -/
abbrev lift : X → PointBlowup e a := PointReplacement.lift

theorem surjective_blowdown : Surjective (blowdown e a) :=
  PointReplacement.surjective_base

theorem injective_exceptional : Injective (exceptional e a) :=
  PointReplacement.injective_exceptional

/-- The exceptional curve is exactly the fiber of the projection over the center. -/
theorem range_exceptional : range (exceptional e a) = blowdown e a ⁻¹' {a} :=
  PointReplacement.range_exceptional

theorem continuous_blowdown : Continuous (blowdown e a) :=
  PointReplacement.continuous_base

theorem continuous_exceptional : Continuous (exceptional e a) :=
  PointReplacement.continuous_exceptional (centeredChart e a).open_source

instance [T2Space X] : T2Space (PointBlowup e a) :=
  PointReplacement.t2Space (mem_centeredChart_source e a)

theorem continuousAt_direction_off (x : X) (hx : x ∈ (centeredChart e a).source) (hne : x ≠ a) :
    ContinuousAt (slope ∘ centeredChart e a) x :=
  (contMDiffAt_slope (mt (centeredChart_eq_zero e a hx).mp hne)).continuousAt.comp
    ((centeredChart e a).continuousAt hx)

variable [T1Space X]

def away : OpenPartialHomeomorph (PointBlowup e a) X :=
  PointReplacement.away (centeredChart e a).open_source (continuousAt_direction_off e a)

theorem isProperMap_blowdown : IsProperMap (blowdown e a) :=
  PointReplacement.isProperMap_base (centeredChart e a).open_source (continuousAt_direction_off e a)

instance [CompactSpace X] : CompactSpace (PointBlowup e a) :=
  PointReplacement.compactSpace (centeredChart e a).open_source (continuousAt_direction_off e a)

instance [ConnectedSpace X] : ConnectedSpace (PointBlowup e a) :=
  PointReplacement.connectedSpace (centeredChart e a).open_source (continuousAt_direction_off e a)

end PointBlowup

end ComplexGeometry
