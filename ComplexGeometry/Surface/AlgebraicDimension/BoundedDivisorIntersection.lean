module

import ComplexGeometry.Surface.AlgebraicDimension.DivisorSectionGrowth
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Bounded losses of sections force numerical triviality
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type u} {A : LineCocycle E X ι} {s : A.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle

namespace IsCompactDivisor

include D d

variable {r : ℤ} (hsq : 0 ≤ A.intersectionNumber d A)
  (hb : ∀ {κ : Type u} (M : LineCocycle E X κ),
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections ≤ r)

include hsq hb

/-- A twist that violates the bound would start an infinite descent
of first cohomology dimensions under successive additions of the divisor. -/
theorem intersectionNumber_add_le_of_section_bound {κ : Type u} (L : LineCocycle E X κ) :
    L.intersectionNumber d A + 1 - arithmeticGenus s ≤ r := by
  have claim (n : ℕ) : ∀ {μ : Type u} (J : LineCocycle E X μ),
      finrank ℂ (J.cohomology 1) = n →
      J.intersectionNumber d A + 1 - arithmeticGenus s ≤ r := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro μ J hn
      by_contra! h
      have hg := (D.intersectionNumber_le_section_difference d (A.tensor J)).trans (hb _)
      obtain ⟨e⟩ := (picardClass_eq_iff (A.homLine (A.tensor J)) J).mp
        (by simp [homLine, picardClass_tensor, picardClass_dual])
      have he : finrank ℂ ((A.homLine (A.tensor J)).cohomology 1) =
          finrank ℂ (J.cohomology 1) := (moduleCohomologyEquiv 1 e.moduleIso).finrank_eq
      rw [he, intersectionNumber_tensor_left] at hg
      have hlt : finrank ℂ ((A.tensor J).cohomology 1) < n := by omega
      have hj := ih _ hlt (A.tensor J) rfl
      rw [intersectionNumber_tensor_left] at hj
      omega
  exact claim _ L rfl

/-- This also tests negative intersection by allowing arbitrary integer powers. -/
theorem intersectionNumber_eq_zero_of_section_bound {κ : Type*} (L : LineCocycle E X κ) :
    L.intersectionNumber d A = 0 := by
  have h (n : ℤ) : n * L.intersectionNumber d A + 1 - arithmeticGenus s ≤ r := by
    have ht := D.intersectionNumber_add_le_of_section_bound d hsq hb
      (A.homLine (A.tensor (L.centered.power n)))
    rw [intersectionNumber_homLine_left, intersectionNumber_tensor_left, add_sub_cancel_left,
      intersectionNumber_power_left, L.centeredIso.intersectionNumber_left] at ht
    exact ht
  let N := max 0 (r + arithmeticGenus s)
  have hn : 0 ≤ N := le_max_left _ _
  have hm : r + arithmeticGenus s ≤ N := le_max_right _ _
  rcases lt_trichotomy (L.intersectionNumber d A) 0 with hneg | hz | hpos
  · have hh := mul_le_mul_of_nonneg_left (show L.intersectionNumber d A ≤ -1 by omega) hn
    have := h (-N)
    rw [neg_mul] at this
    simp only [mul_neg, mul_one] at hh
    omega
  · exact hz
  · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ L.intersectionNumber d A by omega) hn
    rw [mul_one] at hh
    have := h N
    omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
