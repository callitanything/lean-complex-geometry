module

import ComplexGeometry.Surface.Intersection.RestrictResidual
import ComplexGeometry.Surface.Normalization.EllipticAdjunction
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# A positive normal power after a canonical shift forces a larger original exponent
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}

private theorem lt_of_shift_power {G : Type*} [CommGroup G] {x : G}
    (hi : ∀ l : ℕ, 0 < l → x ^ l ≠ 1) {j k n a : ℕ} (ha : 0 < a)
    (he : (x ^ j * (x ^ k)⁻¹) ^ n = x ^ a) : k < j := by
  by_contra! hj
  apply hi (a + (k - j) * n) (by omega)
  rw [pow_add, pow_mul, ← he, ← mul_pow, mul_right_comm (x ^ j), ← pow_add,
    Nat.add_sub_of_le hj, mul_inv_cancel, one_pow]

/-- The new curve need not be a component of the original divisor. Stripping
the original section on it first supplies a bounded exponent, possibly zero. -/
theorem IsReducedSection.exists_larger_exponent (hr : R.IsReducedSection s S)
    (Y : CompactNormalization E S)
    (hg : curveGenus Y.Source = 1) (hs : IsSmoothHypersurface ℂ E S)
    (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R)
    (hrr : R.intersectionNumber d R = 0) (hlr : L.intersectionNumber d R = 0)
    (ht : t ≠ 0) (hi : ∀ l : ℕ, 0 < l → (R.pullback Y.holomorphic).picardClass ^ l ≠ 1)
    {k n a : ℕ} (ha : 0 < a)
    (he : (((L.tensor ((canonicalLine E X).power k)).power n).pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass ^ a) :
    ∃ j : ℕ, k < j ∧ (j : ℤ) ≤ F.intersectionNumber d L ∧
      (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ j := by
  obtain ⟨j, hb, -, -, h⟩ := hr.exists_restriction_power Y hf hfr ht
  have hj := h (by rw [hrr, mul_zero, hlr])
  refine ⟨j, ?_, hb, hj⟩
  rw [pullback_power, pullback_tensor, pullback_power, picardClass_power, zpow_natCast,
    picardClass_tensor, picardClass_power, zpow_natCast, hj,
    hr.canonical_restriction_of_genus_one d Y hg hs, inv_pow] at he
  exact lt_of_shift_power hi ha he

end ComplexGeometry.LineCocycle
