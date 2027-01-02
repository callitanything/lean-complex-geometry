module

public import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor
import ComplexGeometry.Divisor.Multiplicity.CurveOrderSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder

/-!
# The sum of infinitely near multiplicities is at most the original multiplicity

Equality at a single point forces all other directions to miss the strict
transform.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem finite_tangent_directions :
    {b | (strictTransform e a s hs).val (exceptional e a b) = 0}.Finite :=
  finite_zeroSet _ (tangentSection_ne_zero e a s hs)

theorem finite_exceptional_intersection :
    (range (exceptional e a) ∩ {p | (strictTransform e a s hs).val p = 0}).Finite := by
  apply ((finite_tangent_directions e a s hs).image (exceptional e a)).subset
  rintro p ⟨⟨b,rfl⟩,hb⟩
  exact ⟨b,hb,rfl⟩

theorem sum_tangent_orders_le (T : Finset RiemannSphere) :
    ∑ b ∈ T, (tangentLine e a s).vanishingOrder (tangentSection e a s hs) b ≤
      L.multiplicityAt s a := by
  have h := sum_vanishingOrder_le (tangentSection_ne_zero e a s hs)
    (transformLine_degree e a L (L.multiplicityAt s a).toNat) T
  rwa [ENat.natCast_toNat hs] at h

theorem sum_multiplicityAt_exceptional_le (T : Finset RiemannSphere) :
    ∑ b ∈ T, (strictTransformLine e a s).multiplicityAt
      (strictTransform e a s hs) (exceptional e a b) ≤ L.multiplicityAt s a :=
  (Finset.sum_le_sum fun b _ ↦ multiplicityAt_exceptional_le_order e a s hs b).trans
    (sum_tangent_orders_le e a s hs T)

theorem multiplicityAt_exceptional_le (b : RiemannSphere) :
    (strictTransformLine e a s).multiplicityAt
      (strictTransform e a s hs) (exceptional e a b) ≤ L.multiplicityAt s a := by
  simpa only [Finset.sum_singleton] using sum_multiplicityAt_exceptional_le e a s hs {b}

theorem eq_of_multiplicityAt_exceptional_eq {b c : RiemannSphere}
    (h : (strictTransformLine e a s).multiplicityAt
      (strictTransform e a s hs) (exceptional e a b) = L.multiplicityAt s a)
    (hc : (strictTransform e a s hs).val (exceptional e a c) = 0) : c = b := by
  classical
  by_contra hne
  have ht := sum_multiplicityAt_exceptional_le e a s hs {c,b}
  rw [Finset.sum_pair hne,h] at ht
  have hz := (multiplicityAt_pos _ _).mpr hc
  exact hz.not_ge ((ENat.addLECancellable_of_ne_top hs)
    (by rw [add_comm,add_zero]; exact ht))

end PointBlowup

end ComplexGeometry
