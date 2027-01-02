module

import ComplexGeometry.Algebra.Polynomial.FiniteSpecialization
import ComplexGeometry.LineBundle.Section.Proportionality
import ComplexGeometry.Divisor.Jet.QuotientValue
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Specialization of meromorphic ratios in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x : M} {i : ι} {L : LineCocycle E M ι}
  {s t : L.sections} {K : LineCocycle E M κ} {u v : K.sections} {C : Set M}

variable [ConnectedSpace M] (ha : algebraicDimension E M ≤ 1)
  (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)

include ha hs ht hv in
/-- A single finite set contains the second ratio at all regular points
of the two quotients where the first quotient vanishes. -/
theorem finite_ratios_along_zero (u : K.sections) :
    ∃ Z : Set ℂ, Z.Finite ∧
      ∀ x, s.val x = 0 → t.val x ≠ 0 → v.val x ≠ 0 → u.val x / v.val x ∈ Z := by
  have h₁ := L.dense_nonzero ht
  have h₂ := K.dense_nonzero hv
  have hne := (meromorphicQuotient_eq_zero_iff s t h₁).not.mpr hs
  obtain ⟨Z, hZ, h⟩ := finite_specializations_of_trdeg_le_one
    (show Algebra.trdeg ℂ (meromorphicFunctions E M) ≤ 1 from ha) hne
    (meromorphicQuotient u v h₂)
  refine ⟨Z, hZ, fun y hy hty hvy ↦ ?_⟩
  obtain ⟨a, hfa, hea⟩ := exists_germ_meromorphicQuotient s t h₁ hty
  obtain ⟨b, hfb, heb⟩ := exists_germ_meromorphicQuotient u v h₂ hvy
  rw [← heb]
  exact h (meromorphicFunctions.germ E y) (toFraction E y) injective_toFraction value hfa hfb
    (by rw [hea, hy, zero_div])

include ha hs in
theorem proportional_on_pencil_member
    (hC : IsIrreducibleAnalyticSubset E C) (hz : ∀ x ∈ C, s.val x = 0)
    (htC : ∃ x ∈ C, t.val x ≠ 0) (hvC : ∃ x ∈ C, v.val x ≠ 0) (u : K.sections) :
    ∃ c : ℂ, ∀ x ∈ C, u.val x = c * v.val x := by
  have ht' : t ≠ 0 := by
    obtain ⟨x, _, hx⟩ := htC
    rintro rfl
    exact hx rfl
  have hv' : v ≠ 0 := by
    obtain ⟨x, _, hx⟩ := hvC
    rintro rfl
    exact hx rfl
  obtain ⟨Z, hZ, h⟩ := finite_ratios_along_zero ha hs ht' hv' u
  exact proportional_on_irreducible_of_finite_ratios hC htC hvC hZ fun y hy ↦ h y (hz y hy)

end LineCocycle

end ComplexGeometry
