module

public import ComplexGeometry.Surface.Intersection.Local.LocalIntersection
public import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree

/-!
# Intersection numbers as sums of local orders

The curve may be parametrized with multiplicities. We only exclude
containment of its entire image in the divisor.
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsSmoothHypersurface

open LineCocycle

variable {E M : Type*} {B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {S : Set M} (D : IsSmoothHypersurface ℂ E S) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

variable [ConnectedSpace B] (hn : ¬ range i ⊆ S)

/-- Pullback of a smooth divisor to a curve meeting its complement. -/
def intersectionDivisor : Function.locallyFinsupp B ℤ :=
  ((D.line e).pullback hi).zeroDivisor _ ((D.restrictionSection_ne_zero_iff e hi).mpr hn)

theorem intersectionDivisor_apply (b : B) :
    D.intersectionDivisor e hi hn b = ((D.intersectionOrder e hi b).toNat : ℤ) := rfl

theorem intersectionDivisor_nonneg : 0 ≤ D.intersectionDivisor e hi hn :=
  zeroDivisor_nonneg _ _

theorem support_intersectionDivisor :
    support (D.intersectionDivisor e hi hn) = i ⁻¹' S := by
  rw [intersectionDivisor,support_zeroDivisor]
  exact Set.ext (D.restrictionSection_zero_iff e hi)

variable [CompactSpace B] [T2Space B]

omit [T2Space B] in
include D e hi hn in
theorem finite_preimage : (i ⁻¹' S).Finite := by
  rw [← D.support_intersectionDivisor e hi hn]
  exact (D.intersectionDivisor e hi hn).finite_support

theorem degree_intersectionDivisor :
    CurveDivisor.degree (D.intersectionDivisor e hi hn) = D.intersectionWith hi e :=
  degree_zeroDivisor _

include hn

theorem intersectionWith_eq_finsum :
    D.intersectionWith hi e = ∑ᶠ b, ((D.intersectionOrder e hi b).toNat : ℤ) :=
  (D.degree_intersectionDivisor e hi hn).symm

theorem intersectionWith_eq_sum :
    D.intersectionWith hi e =
      ∑ b ∈ (D.finite_preimage e hi hn).toFinset, ((D.intersectionOrder e hi b).toNat : ℤ) := by
  rw [D.intersectionWith_eq_finsum e hi hn]
  apply finsum_eq_sum_of_support_subset
  intro b hb
  rw [Finset.mem_coe,Set.Finite.mem_toFinset,← D.support_intersectionDivisor e hi hn]
  exact hb

theorem intersectionOrder_le_intersectionWith (b : B) :
    ((D.intersectionOrder e hi b).toNat : ℤ) ≤ D.intersectionWith hi e :=
  (CurveDivisor.coeff_le_degree (D.intersectionDivisor_nonneg e hi hn) b).trans_eq
    (D.degree_intersectionDivisor e hi hn)

theorem intersectionWith_nonneg : 0 ≤ D.intersectionWith hi e :=
  (CurveDivisor.degree_nonneg (D.intersectionDivisor_nonneg e hi hn)).trans_eq
    (D.degree_intersectionDivisor e hi hn)

theorem intersectionWith_eq_zero_iff :
    D.intersectionWith hi e = 0 ↔ Disjoint S (range i) := by
  rw [← D.degree_intersectionDivisor e hi hn,
    CurveDivisor.degree_eq_zero_iff (D.intersectionDivisor_nonneg e hi hn),
    ← Set.preimage_eq_empty_iff,← D.support_intersectionDivisor e hi hn]
  constructor
  · intro h
    simp [h]
  · intro h
    ext b
    exact congrFun (Function.support_eq_empty_iff.mp h) b

theorem intersectionWith_pos_iff :
    0 < D.intersectionWith hi e ↔ (S ∩ range i).Nonempty := by
  rw [lt_iff_le_and_ne, and_iff_right (D.intersectionWith_nonneg e hi hn),ne_comm,
    ne_eq,D.intersectionWith_eq_zero_iff e hi hn,Set.not_disjoint_iff_nonempty_inter]

end ComplexGeometry.IsSmoothHypersurface
