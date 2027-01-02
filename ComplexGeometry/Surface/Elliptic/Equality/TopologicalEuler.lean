module

import ComplexGeometry.Surface.Cover.TorsionField
import ComplexGeometry.Surface.Elliptic.Discriminant.PeriodLineOrder
import ComplexGeometry.Surface.Elliptic.Equality.SimplePrimitiveEquality
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFieldChange
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# Vanishing of the topological Euler number in the equality case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle TauCeti

open scoped TauCeti.ComplexManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

/-- Multiple fibers are allowed. It is the differential of the primitive
equation that detects zeros of a normalized local vertical field. -/
theorem eulerChar_eq_zero_of_structureEulerChar_eq_zero (hm : IsRelativelyMinimal E p)
    (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨hB,hc,hb⟩ := f.base_properties
  have : Nonempty X := f.surjective.nonempty
  obtain ⟨D⟩ := f.nonempty_periodData hm
  apply (D.R.pullback f.holomorphic).eulerChar_eq_zero_of_twisted_field
    (verticalField f.holomorphic f.surjective D.R D.U D.correction D.e)
    (surface_finrank D.e) ((D.isTorsion_of_euler_eq_zero hχ).pullback f.holomorphic)
  · exact fun i x hi ↦ holomorphic_verticalField f.holomorphic f.surjective D.R D.U
      D.correction D.e hi
  · exact fun i j x hi hj ↦ verticalField_change f.holomorphic f.surjective D.R D.U
      D.correction D.e hi hj
  · intro i x hi
    have h := f.isDefiningSection_of_euler_eq_zero hm hχ (p x)
    exact (verticalField_ne_zero_iff f.holomorphic f.surjective D.R D.U
      D.correction D.e hi).mpr (h.transverse x ((h.zero_iff x).mpr rfl))

end ComplexGeometry.IsEllipticFibration
