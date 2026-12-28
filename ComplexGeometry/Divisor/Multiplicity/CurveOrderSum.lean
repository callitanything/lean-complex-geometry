module

public import ComplexGeometry.Divisor.Multiplicity.CurveMultiplicity
public import ComplexGeometry.Curve.Degree.Basic

/-!
# Upper bounds for the sum of multiplicities at a finite set of points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace CurveDivisor

theorem sum_coeff_le_degree {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {D : Function.locallyFinsupp B ℤ} (h : 0 ≤ D) (T : Finset B) :
    ∑ b ∈ T, D b ≤ degree D := by
  classical
  have he : degree D = ∑ b ∈ T ∪ D.finite_support.toFinset, D b := by
    apply finsum_eq_sum_of_support_subset
    exact fun b hb ↦ Finset.mem_union_right _ (D.finite_support.mem_toFinset.mpr hb)
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i _ _ ↦ h i

end CurveDivisor

namespace LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]
  {L : LineCocycle ℂ B ι} {s : L.sections}

theorem sum_vanishingOrder_le {n : ℕ} (hs : s ≠ 0) (hd : L.degree = n) (T : Finset B) :
    ∑ b ∈ T, L.vanishingOrder s b ≤ (n : ℕ∞) := by
  have h := CurveDivisor.sum_coeff_le_degree (L.zeroDivisor_nonneg hs) T
  rw [degree_zeroDivisor hs,hd] at h
  simp only [zeroDivisor_apply] at h
  have h' : ∑ b ∈ T, (L.vanishingOrder s b).toNat ≤ n := by exact_mod_cast h
  have hh := ENat.natCast_le_natCast.mpr h'
  simpa only [Nat.cast_sum, ENat.natCast_toNat (L.vanishingOrder_ne_top hs _)] using hh

end LineCocycle

end ComplexGeometry
