module

public import ComplexGeometry.Surface.Intersection.Local.LocalIntersection
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection

/-!
# Intersection numbers as sums of local orders

The curve may be parametrized with multiplicities. We only exclude
containment of its entire image in the divisor.
-/

public noncomputable section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsSmoothHypersurface

open LineCocycle

variable {E M : Type*} {B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {S : Set M} (D : IsSmoothHypersurface ℂ E S)
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

variable [ConnectedSpace B] (hn : ¬ range i ⊆ S)

/-- Pullback of a smooth divisor to a curve meeting its complement. -/
@[expose] def intersectionDivisor : Function.locallyFinsupp B ℤ :=
  ((D.line).pullback hi).zeroDivisor _ ((D.restrictionSection_ne_zero_iff hi).mpr hn)

theorem intersectionDivisor_apply (b : B) :
    D.intersectionDivisor hi hn b = ((D.intersectionOrder hi b).toNat : ℤ) := rfl

theorem intersectionDivisor_nonneg : 0 ≤ D.intersectionDivisor hi hn :=
  zeroDivisor_nonneg _ _

theorem support_intersectionDivisor :
    support (D.intersectionDivisor hi hn) = i ⁻¹' S := by
  rw [intersectionDivisor,support_zeroDivisor]
  exact Set.ext (D.restrictionSection_zero_iff hi)

variable [CompactSpace B] [T2Space B]

omit [T2Space B] in
include D hi hn in
/-- A compact curve not contained in the divisor meets it at finitely many parameters. -/
theorem finite_preimage : (i ⁻¹' S).Finite := by
  rw [← D.support_intersectionDivisor hi hn]
  exact (D.intersectionDivisor hi hn).finite_support

theorem degree_intersectionDivisor :
    CurveDivisor.degree (D.intersectionDivisor hi hn) = D.intersectionWith hi :=
  degree_zeroDivisor _

include hn

theorem intersectionWith_eq_finsum :
    D.intersectionWith hi = ∑ᶠ b, ((D.intersectionOrder hi b).toNat : ℤ) :=
  (D.degree_intersectionDivisor hi hn).symm

/-- The intersection number is the sum of the local intersection orders. -/
theorem intersectionWith_eq_sum :
    D.intersectionWith hi =
      ∑ b ∈ (D.finite_preimage hi hn).toFinset, ((D.intersectionOrder hi b).toNat : ℤ) := by
  rw [D.intersectionWith_eq_finsum hi hn]
  apply finsum_eq_sum_of_support_subset
  intro b hb
  rw [Finset.mem_coe,Set.Finite.mem_toFinset,← D.support_intersectionDivisor hi hn]
  exact hb

theorem intersectionOrder_le_intersectionWith (b : B) :
    ((D.intersectionOrder hi b).toNat : ℤ) ≤ D.intersectionWith hi :=
  (CurveDivisor.coeff_le_degree (D.intersectionDivisor_nonneg hi hn) b).trans_eq
    (D.degree_intersectionDivisor hi hn)

theorem intersectionWith_nonneg : 0 ≤ D.intersectionWith hi :=
  (CurveDivisor.degree_nonneg (D.intersectionDivisor_nonneg hi hn)).trans_eq
    (D.degree_intersectionDivisor hi hn)

theorem intersectionWith_eq_zero_iff :
    D.intersectionWith hi = 0 ↔ Disjoint S (range i) := by
  rw [← D.degree_intersectionDivisor hi hn,
    CurveDivisor.degree_eq_zero_iff (D.intersectionDivisor_nonneg hi hn),
    ← Set.preimage_eq_empty_iff,← D.support_intersectionDivisor hi hn]
  constructor
  · intro h
    simp [h]
  · intro h
    ext b
    exact congrFun (Function.support_eq_empty_iff.mp h) b

theorem intersectionWith_pos_iff :
    0 < D.intersectionWith hi ↔ (S ∩ range i).Nonempty := by
  rw [lt_iff_le_and_ne, and_iff_right (D.intersectionWith_nonneg hi hn),ne_comm,
    ne_eq,D.intersectionWith_eq_zero_iff hi hn,Set.not_disjoint_iff_nonempty_inter]

end ComplexGeometry.IsSmoothHypersurface
