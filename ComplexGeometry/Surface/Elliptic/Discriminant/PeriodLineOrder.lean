module

import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantDegree
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Surface.Elliptic.Period.PeriodData

/-!
# Torsion of the first direct image from the period discriminant
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)

/-- The discriminant trivializes the inverse twelfth power. The order of the
line may be strictly smaller than twelve. -/
theorem euler_eq_zero_iff_twelfth_power :
    structureEulerChar E X = 0 ↔ (D.R.power 12).IsTrivial := by
  constructor
  · intro h
    have ht : (D.R.power (-12)).IsTrivial := ⟨D.discriminant,D.euler_eq_zero_iff.mp h⟩
    rw [D.R.isTrivial_power_iff,dvd_neg] at ht
    exact (D.R.isTrivial_power_iff 12).mpr ht
  · intro h
    have he := h.degree_eq_zero
    rw [degree_power] at he
    rw [D.euler]
    omega

theorem isTorsion_of_euler_eq_zero (h : structureEulerChar E X = 0) :
    D.R.IsTorsion :=
  ⟨12,by decide, D.euler_eq_zero_iff_twelfth_power.mp h⟩

end ComplexGeometry.IsEllipticFibration.PeriodData
