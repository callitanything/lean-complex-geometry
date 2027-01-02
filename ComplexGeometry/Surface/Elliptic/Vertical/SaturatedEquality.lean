module

import ComplexGeometry.Surface.Elliptic.Discriminant.EulerSmoothSupport
public import ComplexGeometry.Surface.Elliptic.Period.PeriodData
public import ComplexGeometry.Surface.Elliptic.Vertical.VerticalPairing
import ComplexGeometry.Surface.Elliptic.Vertical.VerticalPairingSign

/-!
# Testing vanishing against the saturated vertical field
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)

/-- With no zero of the original period field, each primitive equation
has surjective differential at every point of its zero set. -/
theorem structureEulerChar_eq_zero_of_period_field
    (hm : IsRelativelyMinimal E p)
    (hn : ∀ x, verticalField f.holomorphic f.surjective D.R D.U D.correction D.e (D.R.indexAt (p x)) x ≠ 0) :
    structureEulerChar E X = 0 := by
  apply (f.euler_eq_zero_iff_primitiveFiber hm).mpr
  intro b
  refine ⟨fun x ↦ primitiveFiberSection_zero_iff f.holomorphic f.surjective b x,?_⟩
  intro x hx
  have hb := (primitiveFiberSection_zero_iff f.holomorphic f.surjective b x).mp hx
  subst b
  exact (verticalField_ne_zero_iff f.holomorphic f.surjective D.R D.U D.correction
    D.e (x := x) (D.R.mem_domain (p x))).mp (hn x)

theorem structureEulerChar_eq_zero_of_saturated_field
    (hm : IsRelativelyMinimal E p) (S : Set B) [Fintype S]
    (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y)
    (he : ∀ x, (verticalExcessSection f.holomorphic f.surjective S).val x • V x =
        verticalField f.holomorphic f.surjective D.R D.U D.correction D.e (D.R.indexAt (p x)) x)
    (hz : (f.saturatedVerticalLine S D.R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S D.R).homLine ((canonicalLine E X).power (-1 : ℤ))) = 0)
    (hn : ∀ x, V x ≠ 0) : structureEulerChar E X = 0 := by
  apply D.structureEulerChar_eq_zero_of_period_field hm
  intro x
  rw [← he x]
  exact smul_ne_zero ((f.vertical_pairing_eq_zero_iff S D.R hm).mp hz x) (hn x)

end ComplexGeometry.IsEllipticFibration.PeriodData
